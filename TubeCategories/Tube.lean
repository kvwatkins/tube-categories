/-
The tube category of a monoidal category, with dualisable residuals.

A tube from `Z` to `Q` is represented by an object `M` together with a chosen
right dual `D` (an exact pairing of `M` and `D`) and a morphism

    φ : (M ⊗ Z) ⊗ D ⟶ Q,

modulo sliding a morphism `m : M ⟶ M'` across `φ`, where on the dual side `m`
acts through its mate `n : D' ⟶ D`.  Composition tensors the residuals:
`[K | ψ] ∘ [M | φ] = [K ⊗ M | ψ ∘ (K ⊗ φ ⊗ K*)]`.

Since the dual is part of the representative, no rigidity assumption on `C` is
needed: the coend runs over the dualisable objects.  For a rigid category this
is the tube category `Tube(C)` of the paper; in general it is `Tube^d(C)`.

Main results:
* `instance : Category (Tube C)`;
* `tubeToCtx : Tube C ⥤ (Context C)ᵒᵖ`, the functor `Γ` of the paper, sending
  `[M | φ]` to the context `⟨M, M* | η_M, φ⟩`.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Opposites
import TubeCategories.Contexts

set_option linter.unusedSimpArgs false

open CategoryTheory MonoidalCategory Opposite

namespace OpticsTube

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coevaluation of the tensor product of two exact pairings. -/
theorem coev_tensor {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ⊗≫ (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ⊗≫ 𝟙 _ := rfl

/-- The coevaluation of the unit pairing. -/
theorem coev_unit : η_ (𝟙_ C) (𝟙_ C) = (ρ_ _).inv := rfl

/-- A representative of a tube from `Z` to `Q`. -/
structure PreTube (Z Q : C) where
  /-- the residual going around the hole -/
  M : C
  /-- its chosen right dual -/
  D : C
  /-- the duality data -/
  [pairing : ExactPairing M D]
  /-- the morphism -/
  φ : (M ⊗ Z) ⊗ D ⟶ Q

attribute [instance] PreTube.pairing

namespace PreTube

/-- Build a representative from explicit data. -/
abbrev of {Z Q : C} (M D : C) [ExactPairing M D] (φ : (M ⊗ Z) ⊗ D ⟶ Q) : PreTube Z Q :=
  { M := M, D := D, φ := φ }

/-- The generating relation: a morphism `m` of residuals, with mate `n`, may be
moved from one side of the tube to the other. -/
inductive Rel {Z Q : C} : PreTube Z Q → PreTube Z Q → Prop
  | slide {M M' D D' : C} [ExactPairing M D] [ExactPairing M' D'] (m : M ⟶ M') (n : D' ⟶ D)
      (h : η_ M D ≫ m ▷ D = η_ M' D' ≫ M' ◁ n) (ψ : (M' ⊗ Z) ⊗ D ⟶ Q) :
      Rel (of M D ((m ▷ Z) ▷ D ≫ ψ)) (of M' D' ((M' ⊗ Z) ◁ n ≫ ψ))

/-- `Rel.slide` with the two composites supplied up to equality. -/
theorem Rel.of_eq {Z Q M M' D D' : C} [ExactPairing M D] [ExactPairing M' D']
    (m : M ⟶ M') (n : D' ⟶ D) (h : η_ M D ≫ m ▷ D = η_ M' D' ≫ M' ◁ n)
    (ψ : (M' ⊗ Z) ⊗ D ⟶ Q) {φ : (M ⊗ Z) ⊗ D ⟶ Q} {φ' : (M' ⊗ Z) ⊗ D' ⟶ Q}
    (hφ : φ = (m ▷ Z) ▷ D ≫ ψ) (hφ' : φ' = (M' ⊗ Z) ◁ n ≫ ψ) :
    Rel (of M D φ) (of M' D' φ') := by
  subst hφ; subst hφ'; exact Rel.slide m n h ψ

/-- The identity tube. -/
def id (Z : C) : PreTube Z Z :=
  of (𝟙_ C) (𝟙_ C) ((λ_ Z).hom ▷ _ ≫ (ρ_ Z).hom)

/-- Composition of representatives. -/
def comp {Z Q R : C} (p : PreTube Z Q) (q : PreTube Q R) : PreTube Z R :=
  of (q.M ⊗ p.M) (p.D ⊗ q.D) (𝟙 _ ⊗≫ (q.M ◁ p.φ) ▷ q.D ≫ q.φ)

/-- Sliding in the first tube survives composition. -/
theorem Rel.comp_left {Z Q R : C} {p p' : PreTube Z Q} (h : Rel p p') (q : PreTube Q R) :
    Rel (p.comp q) (p'.comp q) := by
  obtain ⟨m, n, h, ψ⟩ := h
  rename_i M M' D D' _ _
  refine Rel.of_eq (q.M ◁ m) (n ▷ q.D) ?_ (𝟙 _ ⊗≫ (q.M ◁ ψ) ▷ q.D ≫ q.φ) ?_ ?_
  · calc
      _ = η_ q.M q.D ⊗≫ (q.M ◁ (η_ M D ≫ m ▷ D)) ▷ q.D ⊗≫ 𝟙 _ := by
        rw [coev_tensor]; monoidal
      _ = η_ q.M q.D ⊗≫ (q.M ◁ (η_ M' D' ≫ M' ◁ n)) ▷ q.D ⊗≫ 𝟙 _ := by rw [h]
      _ = _ := by rw [coev_tensor]; monoidal
  · simp only [of]; monoidal
  · simp only [of]; monoidal

/-- Sliding in the second tube survives composition. -/
theorem Rel.comp_right {Z Q R : C} (p : PreTube Z Q) {q q' : PreTube Q R} (h : Rel q q') :
    Rel (p.comp q) (p.comp q') := by
  obtain ⟨k, e, h, ψ⟩ := h
  rename_i K K' E E' _ _
  refine Rel.of_eq (k ▷ p.M) (p.D ◁ e) ?_ (𝟙 _ ⊗≫ (K' ◁ p.φ) ▷ E ≫ ψ) ?_ ?_
  · calc
      _ = η_ K E ⊗≫ (K ◁ η_ p.M p.D ≫ k ▷ (p.M ⊗ p.D)) ▷ E ⊗≫ 𝟙 _ := by
        rw [coev_tensor]; monoidal
      _ = η_ K E ⊗≫ (k ▷ 𝟙_ C ≫ K' ◁ η_ p.M p.D) ▷ E ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = (η_ K E ≫ k ▷ E) ⊗≫ (K' ◁ η_ p.M p.D) ▷ E ⊗≫ 𝟙 _ := by monoidal
      _ = (η_ K' E' ≫ K' ◁ e) ⊗≫ (K' ◁ η_ p.M p.D) ▷ E ⊗≫ 𝟙 _ := by rw [h]
      _ = η_ K' E' ⊗≫ ((K' ⊗ 𝟙_ C) ◁ e ≫ (K' ◁ η_ p.M p.D) ▷ E) ⊗≫ 𝟙 _ := by monoidal
      _ = η_ K' E' ⊗≫ ((K' ◁ η_ p.M p.D) ▷ E' ≫ (K' ⊗ p.M ⊗ p.D) ◁ e) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = _ := by rw [coev_tensor]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (K ◁ p.φ ≫ k ▷ Q) ▷ E ≫ ψ := by simp only [comp, of]; monoidal
      _ = 𝟙 _ ⊗≫ (k ▷ _ ≫ K' ◁ p.φ) ▷ E ≫ ψ := by rw [whisker_exchange]
      _ = _ := by monoidal
  · calc
      _ = 𝟙 _ ⊗≫ ((K' ◁ p.φ) ▷ E' ≫ (K' ⊗ Q) ◁ e) ≫ ψ := by simp only [comp, of]; monoidal
      _ = 𝟙 _ ⊗≫ ((K' ⊗ _) ◁ e ≫ (K' ◁ p.φ) ▷ E) ≫ ψ := by rw [← whisker_exchange]
      _ = _ := by monoidal

end PreTube

/-- The hom-set of tubes from `Z` to `Q`: the coend `∫^M C(M ⊗ Z ⊗ M*, Q)` over
dualisable `M`. -/
def Tube.Hom (Z Q : C) : Type max u v := Quot (PreTube.Rel (Z := Z) (Q := Q))

/-- Composition of tubes. -/
def Tube.Hom.comp {Z Q R : C} (a : Tube.Hom Z Q) (b : Tube.Hom Q R) : Tube.Hom Z R :=
  Quot.map₂ PreTube.comp (fun p _ _ h => PreTube.Rel.comp_right p h)
    (fun _ _ q h => PreTube.Rel.comp_left h q) a b

variable (C) in
/-- Objects of the tube category: the objects of `C`. -/
structure Tube where
  /-- the underlying object -/
  obj : C

/-- **The tube category** of a monoidal category (with dualisable residuals). -/
instance : Category (Tube C) where
  Hom Z Q := Tube.Hom Z.obj Q.obj
  id Z := Quot.mk _ (PreTube.id Z.obj)
  comp a b := a.comp b
  id_comp := by
    rintro ⟨Z⟩ ⟨Q⟩ ⟨p⟩
    refine Quot.sound (PreTube.Rel.of_eq (ρ_ p.M).hom (λ_ p.D).inv ?_
      ((p.M ⊗ Z) ◁ (λ_ p.D).hom ≫ p.φ) ?_ ?_)
    · rw [coev_tensor, coev_unit]; monoidal
    · simp only [PreTube.comp, PreTube.id, PreTube.of]; monoidal
    · simp only [PreTube.comp, PreTube.id, PreTube.of]; monoidal
  comp_id := by
    rintro ⟨Z⟩ ⟨Q⟩ ⟨p⟩
    refine Quot.sound (PreTube.Rel.of_eq (λ_ p.M).hom (ρ_ p.D).inv ?_
      ((p.M ⊗ Z) ◁ (ρ_ p.D).hom ≫ p.φ) ?_ ?_)
    · rw [coev_tensor, coev_unit]; monoidal
    · simp only [PreTube.comp, PreTube.id, PreTube.of]; monoidal
    · simp only [PreTube.comp, PreTube.id, PreTube.of]; monoidal
  assoc := by
    rintro ⟨Z⟩ ⟨Q⟩ ⟨R⟩ ⟨S⟩ ⟨p⟩ ⟨q⟩ ⟨r⟩
    refine Quot.sound (PreTube.Rel.of_eq (α_ r.M q.M p.M).inv (α_ p.D q.D r.D).inv ?_
      (𝟙 _ ⊗≫ (r.M ◁ (q.M ◁ p.φ) ▷ q.D) ▷ r.D ≫ (r.M ◁ q.φ) ▷ r.D ≫ r.φ) ?_ ?_)
    · simp only [coev_tensor]; monoidal
    · simp only [PreTube.comp, PreTube.of]; monoidal
    · simp only [PreTube.comp, PreTube.of]; monoidal

/-! ### The functor from tubes to contexts -/

/-- The context `⟨M, M* | η_M, φ⟩` with outer boundary `(𝟙, Q)` and hole `(𝟙, Z)`
associated with a representative of a tube `Z ⟶ Q`. -/
def PreTube.toCtx {Z Q : C} (p : PreTube Z Q) : PreCtx (𝟙_ C) Q (𝟙_ C) Z where
  M := p.M
  N := p.D
  f := η_ p.M p.D ≫ (ρ_ p.M).inv ▷ p.D
  g := p.φ

theorem PreTube.toCtx_of {Z Q : C} (M D : C) [ExactPairing M D] (φ : (M ⊗ Z) ⊗ D ⟶ Q) :
    (PreTube.of M D φ).toCtx = ⟨M, D, η_ M D ≫ (ρ_ M).inv ▷ D, φ⟩ := rfl

/-- `toCtx` is invariant under the tube relation. -/
theorem PreTube.Rel.toCtx_eq {Z Q : C} {p p' : PreTube Z Q} (h : PreTube.Rel p p') :
    (Quot.mk _ p.toCtx : Ctx.Hom (𝟙_ C) Q (𝟙_ C) Z) = Quot.mk _ p'.toCtx := by
  obtain ⟨m, n, h, ψ⟩ := h
  rename_i M M' D D' _ _
  have s₁ : PreCtx.Rel (A := 𝟙_ C) (B := Q) (X := 𝟙_ C) (Y := Z)
      ⟨M', D, (η_ M D ≫ m ▷ D) ≫ (ρ_ M').inv ▷ D, ψ⟩
      ⟨M, D, η_ M D ≫ (ρ_ M).inv ▷ D, (m ▷ Z) ▷ D ≫ ψ⟩ := by
    refine PreCtx.Rel.of_eq m (𝟙 D) _ ψ ?_ ?_
    · simp only [tensorHom_def]; monoidal
    · simp only [tensorHom_def]; monoidal
  have s₂ : PreCtx.Rel (A := 𝟙_ C) (B := Q) (X := 𝟙_ C) (Y := Z)
      ⟨M', D, (η_ M' D' ≫ M' ◁ n) ≫ (ρ_ M').inv ▷ D, ψ⟩
      ⟨M', D', η_ M' D' ≫ (ρ_ M').inv ▷ D', (M' ⊗ Z) ◁ n ≫ ψ⟩ := by
    refine PreCtx.Rel.of_eq (𝟙 M') n _ ψ ?_ ?_
    · simp only [tensorHom_def]; monoidal
    · simp only [tensorHom_def]; monoidal
  rw [h] at s₁
  exact (Quot.sound s₁).symm.trans (Quot.sound s₂)

/-- `toCtx` sends composites to composites (in the opposite order). -/
theorem PreTube.toCtx_comp {Z Q R : C} (p : PreTube Z Q) (q : PreTube Q R) :
    (Quot.mk _ (p.comp q).toCtx : Ctx.Hom (𝟙_ C) R (𝟙_ C) Z) =
      Quot.mk _ (q.toCtx.comp p.toCtx) := by
  have e : (p.comp q).toCtx = q.toCtx.comp p.toCtx := by
    rw [PreTube.comp, PreTube.toCtx_of]
    simp only [PreTube.toCtx, PreCtx.comp]
    congr 1
    · rw [coev_tensor]; monoidal
  rw [e]

/-- **The functor `Γ`** from the tube category to the opposite of the category of
monoidal contexts: `Z ↦ (𝟙, Z)` and `[M | φ] ↦ ⟨M, M* | η_M, φ⟩`. -/
def tubeToCtx : Tube C ⥤ (Context C)ᵒᵖ where
  obj Z := op ⟨𝟙_ C, Z.obj⟩
  map {Z Q} a := Quiver.Hom.op
    (Quot.lift (fun p => (Quot.mk _ p.toCtx : Ctx.Hom (𝟙_ C) Q.obj (𝟙_ C) Z.obj))
      (fun _ _ h => h.toCtx_eq) a)
  map_id := by
    rintro ⟨Z⟩
    apply Quiver.Hom.unop_inj
    refine Quot.sound (PreCtx.Rel.of_eq (𝟙 _) (𝟙 _) _ _ ?_ ?_)
    · change η_ (𝟙_ C) (𝟙_ C) ≫ _ = _
      rw [coev_unit]
      simp only [PreCtx.id, tensorHom_def]
      monoidal
    · simp only [PreTube.id, PreTube.toCtx_of, PreCtx.id, coev_unit, tensorHom_def]
      monoidal
  map_comp := by
    rintro ⟨Z⟩ ⟨Q⟩ ⟨R⟩ ⟨p⟩ ⟨q⟩
    apply Quiver.Hom.unop_inj
    exact PreTube.toCtx_comp p q

end OpticsTube
