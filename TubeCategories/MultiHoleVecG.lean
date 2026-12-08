/-
The multi-hole dictionary for G-graded vector spaces, for an arbitrary group G.

In `Vec_G` the simple objects are the elements of `G`, and every hom-space has a
basis that we describe directly.

* An `n`-hole two-sided comb with outer boundary `(x, y)` and holes
  `(u₁, v₁), …, (uₙ, vₙ)` has basis the lists of residual pairs
  `(a₁, b₁), …, (aₙ, bₙ)` with

    x = a₁ u₁ b₁,   a₁ v₁ b₁ = a₂ u₂ b₂,   …,   aₙ vₙ bₙ = y.

  This is `CombOK`.
* An `n`-legged tube ("multi-tube") from `g₁, …, gₙ` to `h` has basis the lists
  `t₁, …, tₙ` with

    (tₙ gₙ tₙ⁻¹) ⋯ (t₁ g₁ t₁⁻¹) = h.

  This is `MTubeOK`.  Topologically it is a representation of the fundamental
  groupoid of the `n`-holed disc on one marked point per boundary circle: the
  outer boundary loop is a product of conjugates of the loops around the holes.

Main results.

* `combEquiv` : combs with holes `(uᵢ, vᵢ)` and boundary `(x, y)` are in
  bijection with multi-tubes from `vᵢ uᵢ⁻¹` to `y x⁻¹`, by keeping the left
  residuals.
* `CombOK.subst`, `MTubeOK.subst`, `leftResiduals_subst` : the bijection
  respects plugging a comb into a hole (operadic composition).
* `parEquiv` : the same multi-tubes also classify two holes placed side by side
  (the parallel tensor), so sequential and parallel two-hole contexts agree.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.List.Basic

namespace OpticsTube.MultiHole

variable {G : Type*} [Group G]

/-! ### Multi-tubes -/

/-- The ordered product of conjugates `(tₙ gₙ tₙ⁻¹) ⋯ (t₁ g₁ t₁⁻¹)`. -/
def conjProd : List G → List G → G
  | t :: ts, g :: gs => conjProd ts gs * (t * g * t⁻¹)
  | _, _ => 1

@[simp] theorem conjProd_nil_left (gs : List G) : conjProd [] gs = 1 := by
  simp [conjProd]

@[simp] theorem conjProd_nil_right (ts : List G) : conjProd ts [] = 1 := by
  cases ts <;> simp [conjProd]

@[simp] theorem conjProd_cons (t g : G) (ts gs : List G) :
    conjProd (t :: ts) (g :: gs) = conjProd ts gs * (t * g * t⁻¹) := by
  simp [conjProd]

/-- Basis condition for a multi-tube from `gs` to `h`. -/
def MTubeOK (gs : List G) (h : G) (ts : List G) : Prop :=
  ts.length = gs.length ∧ conjProd ts gs = h

theorem conjProd_append {ts₁ gs₁ : List G} (hl : ts₁.length = gs₁.length)
    (ts₂ gs₂ : List G) :
    conjProd (ts₁ ++ ts₂) (gs₁ ++ gs₂) = conjProd ts₂ gs₂ * conjProd ts₁ gs₁ := by
  induction ts₁ generalizing gs₁ with
  | nil =>
    cases gs₁ with
    | nil => simp
    | cons g gs => simp at hl
  | cons t ts ih =>
    cases gs₁ with
    | nil => simp at hl
    | cons g gs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.cons_append, conjProd_cons, ih hl, mul_assoc]

theorem conjProd_scale (a : G) (ts gs : List G) :
    conjProd (ts.map (a * ·)) gs = a * conjProd ts gs * a⁻¹ := by
  induction ts generalizing gs with
  | nil => simp
  | cons t ts ih =>
    cases gs with
    | nil => simp
    | cons g gs =>
      simp only [List.map_cons, conjProd_cons, ih]
      group

/-! ### Two-sided combs -/

/-- The class of a hole `(u, v)`: the object `v * u⁻¹` of the tube category. -/
def cls (p : G × G) : G := p.2 * p.1⁻¹

/-- Basis condition for an `n`-hole two-sided comb.  `CombOK hs x y l` says that
`l` is a list of residual pairs `(aᵢ, bᵢ)` threading from `x` to `y` through the
holes `hs`. -/
def CombOK : List (G × G) → G → G → List (G × G) → Prop
  | [], x, y, [] => x = y
  | p :: hs, x, y, r :: l => r.1 * p.1 * r.2 = x ∧ CombOK hs (r.1 * p.2 * r.2) y l
  | _, _, _, _ => False

@[simp] theorem combOK_nil_nil (x y : G) : CombOK [] x y [] ↔ x = y := by
  simp [CombOK]

@[simp] theorem combOK_cons_cons (p r : G × G) (hs l : List (G × G)) (x y : G) :
    CombOK (p :: hs) x y (r :: l) ↔
      r.1 * p.1 * r.2 = x ∧ CombOK hs (r.1 * p.2 * r.2) y l := by
  simp [CombOK]

@[simp] theorem combOK_nil_cons (r : G × G) (l : List (G × G)) (x y : G) :
    ¬ CombOK [] x y (r :: l) := by
  simp [CombOK]

@[simp] theorem combOK_cons_nil (p : G × G) (hs : List (G × G)) (x y : G) :
    ¬ CombOK (p :: hs) x y [] := by
  simp [CombOK]

theorem CombOK.length_eq {hs l : List (G × G)} {x y : G} (h : CombOK hs x y l) :
    l.length = hs.length := by
  induction hs generalizing x l with
  | nil =>
    cases l with
    | nil => rfl
    | cons r l => simp at h
  | cons p hs ih =>
    cases l with
    | nil => simp at h
    | cons r l =>
      rw [combOK_cons_cons] at h
      simp [ih h.2]

/-- Forget the right residuals. -/
def leftResiduals (l : List (G × G)) : List G := l.map Prod.fst

/-- A comb gives a multi-tube: the boundary class is the product of the
conjugated hole classes. -/
theorem CombOK.conjProd_eq {hs l : List (G × G)} {x y : G} (h : CombOK hs x y l) :
    conjProd (leftResiduals l) (hs.map cls) = y * x⁻¹ := by
  induction hs generalizing x l with
  | nil =>
    cases l with
    | nil =>
      rw [combOK_nil_nil] at h
      subst h
      simp [leftResiduals]
    | cons r l => simp at h
  | cons p hs ih =>
    cases l with
    | nil => simp at h
    | cons r l =>
      rw [combOK_cons_cons] at h
      obtain ⟨hx, hrest⟩ := h
      have key := ih hrest
      simp only [leftResiduals] at key
      simp only [leftResiduals, List.map_cons, conjProd_cons, key, cls]
      subst hx
      group

theorem CombOK.mtubeOK {hs l : List (G × G)} {x y : G} (h : CombOK hs x y l) :
    MTubeOK (hs.map cls) (y * x⁻¹) (leftResiduals l) :=
  ⟨by simp [leftResiduals, h.length_eq], h.conjProd_eq⟩

/-- Rebuild the right residuals of a comb from its left residuals: they are
forced by the boundary. -/
def recon : List (G × G) → G → List G → List (G × G)
  | p :: hs, x, a :: ts =>
    (a, p.1⁻¹ * a⁻¹ * x) :: recon hs (a * p.2 * (p.1⁻¹ * a⁻¹ * x)) ts
  | _, _, _ => []

@[simp] theorem recon_cons_cons (p : G × G) (hs : List (G × G)) (x a : G) (ts : List G) :
    recon (p :: hs) x (a :: ts) =
      (a, p.1⁻¹ * a⁻¹ * x) :: recon hs (a * p.2 * (p.1⁻¹ * a⁻¹ * x)) ts := by
  simp [recon]

@[simp] theorem recon_nil_left (x : G) (ts : List G) :
    recon ([] : List (G × G)) x ts = [] := by
  simp [recon]

@[simp] theorem recon_nil_right (hs : List (G × G)) (x : G) :
    recon hs x [] = [] := by
  cases hs <;> simp [recon]

theorem combOK_recon {hs : List (G × G)} {x y : G} {ts : List G}
    (h : MTubeOK (hs.map cls) (y * x⁻¹) ts) : CombOK hs x y (recon hs x ts) := by
  induction hs generalizing x ts with
  | nil =>
    obtain ⟨hl, hp⟩ := h
    cases ts with
    | nil =>
      simp only [List.map_nil, conjProd_nil_left] at hp
      simp only [recon_nil_left, combOK_nil_nil]
      have : y = 1 * x := by rw [hp]; group
      simpa using this.symm
    | cons t ts => simp at hl
  | cons p hs ih =>
    obtain ⟨hl, hp⟩ := h
    cases ts with
    | nil => simp at hl
    | cons a ts =>
      simp only [List.map_cons, List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.map_cons, conjProd_cons, cls] at hp
      rw [recon_cons_cons, combOK_cons_cons]
      refine ⟨by group, ih ⟨hl, ?_⟩⟩
      have : conjProd ts (hs.map cls) = y * x⁻¹ * (a * (p.2 * p.1⁻¹) * a⁻¹)⁻¹ := by
        rw [← hp]; group
      rw [this]
      group

theorem recon_leftResiduals {hs l : List (G × G)} {x y : G} (h : CombOK hs x y l) :
    recon hs x (leftResiduals l) = l := by
  induction hs generalizing x l with
  | nil =>
    cases l with
    | nil => simp [leftResiduals]
    | cons r l => simp at h
  | cons p hs ih =>
    cases l with
    | nil => simp at h
    | cons r l =>
      rw [combOK_cons_cons] at h
      obtain ⟨hx, hrest⟩ := h
      obtain ⟨a, b⟩ := r
      have hb : p.1⁻¹ * a⁻¹ * x = b := by
        subst hx; group
      have key := ih hrest
      simp only [leftResiduals] at key
      simp only [leftResiduals, List.map_cons, recon_cons_cons, hb, key]

theorem leftResiduals_recon {hs : List (G × G)} {ts : List G} (x : G)
    (hl : ts.length = hs.length) : leftResiduals (recon hs x ts) = ts := by
  induction hs generalizing x ts with
  | nil =>
    cases ts with
    | nil => simp [leftResiduals]
    | cons t ts => simp at hl
  | cons p hs ih =>
    cases ts with
    | nil => simp at hl
    | cons a ts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have key := ih (a * p.2 * (p.1⁻¹ * a⁻¹ * x)) hl
      simp only [leftResiduals] at key
      simp only [leftResiduals, recon_cons_cons, List.map_cons, key]

/-- **The multi-hole dictionary for `Vec_G`.**  Two-sided combs with holes
`(uᵢ, vᵢ)` and outer boundary `(x, y)` are in bijection with multi-tubes from the
classes `vᵢ uᵢ⁻¹` to `y x⁻¹`.  For one hole this is the equivalence between the
two-sided double and the tube category. -/
def combEquiv (hs : List (G × G)) (x y : G) :
    { l : List (G × G) // CombOK hs x y l } ≃
      { ts : List G // MTubeOK (hs.map cls) (y * x⁻¹) ts } where
  toFun l := ⟨leftResiduals l.1, l.2.mtubeOK⟩
  invFun ts := ⟨recon hs x ts.1, combOK_recon ts.2⟩
  left_inv l := Subtype.ext (recon_leftResiduals l.2)
  right_inv ts := Subtype.ext (leftResiduals_recon x (by simpa using ts.2.1))

/-! ### Substitution: plugging a comb into a hole -/

/-- Rescale the residuals of an inner comb by the residual pair `(a, b)` of the
hole it is plugged into. -/
def scale (a b : G) (l : List (G × G)) : List (G × G) :=
  l.map fun r => (a * r.1, r.2 * b)

theorem CombOK.scale {ks l : List (G × G)} {u v : G} (h : CombOK ks u v l) (a b : G) :
    CombOK ks (a * u * b) (a * v * b) (scale a b l) := by
  induction ks generalizing u l with
  | nil =>
    cases l with
    | nil =>
      rw [combOK_nil_nil] at h
      subst h
      simp [MultiHole.scale]
    | cons r l => simp at h
  | cons p ks ih =>
    cases l with
    | nil => simp at h
    | cons r l =>
      rw [combOK_cons_cons] at h
      obtain ⟨hx, hrest⟩ := h
      have key := ih hrest
      simp only [MultiHole.scale] at key
      simp only [MultiHole.scale, List.map_cons, combOK_cons_cons]
      refine ⟨by subst hx; group, ?_⟩
      have e : a * r.1 * p.2 * (r.2 * b) = a * (r.1 * p.2 * r.2) * b := by group
      rw [e]
      exact key

/-- Combs concatenate along a shared intermediate boundary. -/
theorem combOK_append {hs₁ l₁ : List (G × G)} (hl : l₁.length = hs₁.length)
    (hs₂ l₂ : List (G × G)) (x y : G) :
    CombOK (hs₁ ++ hs₂) x y (l₁ ++ l₂) ↔
      ∃ z, CombOK hs₁ x z l₁ ∧ CombOK hs₂ z y l₂ := by
  induction hs₁ generalizing x l₁ with
  | nil =>
    cases l₁ with
    | nil => simp
    | cons r l => simp at hl
  | cons p hs ih =>
    cases l₁ with
    | nil => simp at hl
    | cons r l =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.cons_append, combOK_cons_cons, ih hl]
      constructor
      · rintro ⟨hx, z, h1, h2⟩
        exact ⟨z, ⟨hx, h1⟩, h2⟩
      · rintro ⟨z, ⟨hx, h1⟩, h2⟩
        exact ⟨hx, z, h1, h2⟩

/-- **Substitution of combs.**  Plugging an inner comb with boundary `(u, v)`
into the hole `(u, v)` of an outer comb gives a comb. -/
theorem CombOK.subst {hs₁ hs₂ ks l₁ l₂ l' : List (G × G)} {x y u v a b : G}
    (hl : l₁.length = hs₁.length)
    (hout : CombOK (hs₁ ++ (u, v) :: hs₂) x y (l₁ ++ (a, b) :: l₂))
    (hin : CombOK ks u v l') :
    CombOK (hs₁ ++ (ks ++ hs₂)) x y (l₁ ++ (MultiHole.scale a b l' ++ l₂)) := by
  rw [combOK_append hl] at hout ⊢
  obtain ⟨z, h1, h2⟩ := hout
  refine ⟨z, h1, ?_⟩
  rw [combOK_cons_cons] at h2
  obtain ⟨hz, h3⟩ := h2
  have hsc := hin.scale a b
  rw [combOK_append (by simpa [MultiHole.scale] using hin.length_eq)]
  refine ⟨a * v * b, ?_, h3⟩
  simpa [← hz] using hsc

/-- **Substitution of multi-tubes.**  Plugging a multi-tube from `ks` to `g`
into the leg `g` of an outer multi-tube, with all of its legs transported by the
residual `t` of that leg. -/
theorem MTubeOK.subst {gs₁ gs₂ ks ts₁ ts₂ ts' : List G} {h g t : G}
    (hl : ts₁.length = gs₁.length)
    (hout : MTubeOK (gs₁ ++ g :: gs₂) h (ts₁ ++ t :: ts₂))
    (hin : MTubeOK ks g ts') :
    MTubeOK (gs₁ ++ (ks ++ gs₂)) h (ts₁ ++ (ts'.map (t * ·) ++ ts₂)) := by
  obtain ⟨hlo, hpo⟩ := hout
  obtain ⟨hli, hpi⟩ := hin
  have hl2 : ts₂.length = gs₂.length := by
    simp only [List.length_append, List.length_cons, hl] at hlo
    omega
  refine ⟨by simp [hl, hli, hl2], ?_⟩
  rw [conjProd_append hl, conjProd_cons] at hpo
  rw [conjProd_append hl, conjProd_append (by simpa using hli), conjProd_scale, hpi]
  rw [← hpo]

/-- The dictionary commutes with substitution: keeping left residuals turns
plugging-in of combs into plugging-in of multi-tubes. -/
theorem leftResiduals_subst (l₁ l₂ l' : List (G × G)) (a b : G) :
    leftResiduals (l₁ ++ (scale a b l' ++ l₂)) =
      leftResiduals l₁ ++ ((leftResiduals l').map (a * ·) ++ leftResiduals l₂) := by
  simp [leftResiduals, scale, Function.comp_def]

/-! ### Two holes side by side -/

/-- Basis of the two-hole *parallel* context: holes `(u₁, v₁)` and `(u₂, v₂)`
sit side by side, separated by residuals `a`, `b`, `c`. -/
structure ParHom (x y u₁ v₁ u₂ v₂ : G) where
  /-- left residual -/
  a : G
  /-- middle residual -/
  b : G
  /-- right residual -/
  c : G
  hx : a * u₁ * b * u₂ * c = x
  hy : a * v₁ * b * v₂ * c = y

@[ext] theorem ParHom.ext' {x y u₁ v₁ u₂ v₂ : G} {p q : ParHom x y u₁ v₁ u₂ v₂}
    (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c) : p = q := by
  cases p; cases q; cases ha; cases hb; cases hc; rfl

/-- **Parallel contexts are multi-tubes too.**  Two holes side by side are
classified by the same two-legged tubes as two nested holes, via
`(a, b, c) ↦ (a, a v₁ b)`. -/
def parEquiv (x y u₁ v₁ u₂ v₂ : G) :
    ParHom x y u₁ v₁ u₂ v₂ ≃
      { ts : List G // MTubeOK [cls (u₁, v₁), cls (u₂, v₂)] (y * x⁻¹) ts } where
  toFun p := ⟨[p.a, p.a * v₁ * p.b], rfl, by
    obtain ⟨a, b, c, hx, hy⟩ := p
    subst hx; subst hy
    simp only [conjProd_cons, conjProd_nil_left, cls]
    group⟩
  invFun ts :=
    match ts with
    | ⟨[t₁, t₂], h⟩ =>
      { a := t₁
        b := v₁⁻¹ * t₁⁻¹ * t₂
        c := u₂⁻¹ * (v₁⁻¹ * t₁⁻¹ * t₂)⁻¹ * u₁⁻¹ * t₁⁻¹ * x
        hx := by group
        hy := by
          have hp := h.2
          simp only [conjProd_cons, conjProd_nil_left, cls] at hp
          have hy' : y = 1 * (t₂ * (v₂ * u₂⁻¹) * t₂⁻¹) * (t₁ * (v₁ * u₁⁻¹) * t₁⁻¹) * x := by
            rw [hp]; group
          rw [hy']
          group }
    | ⟨[], h⟩ => absurd h.1 (by simp)
    | ⟨[_], h⟩ => absurd h.1 (by simp)
    | ⟨_ :: _ :: _ :: _, h⟩ => absurd h.1 (by simp)
  left_inv p := by
    obtain ⟨a, b, c, hx, hy⟩ := p
    subst hx
    apply ParHom.ext' <;> simp <;> group
  right_inv ts := by
    obtain ⟨ts, hl, hp⟩ := ts
    match ts, hl with
    | [t₁, t₂], _ => simp; group

end OpticsTube.MultiHole
