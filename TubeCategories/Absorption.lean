/-
The absorption lemma.

Let `R` be an object of a monoidal category with a left dual `L` and a right
dual `R'`.  For objects `Z`, `T`, `Q` there is a bijection

    ∫^K C(R ⊗ (K ⊗ Z ⊗ K*) ⊗ T, Q)  ≃  ∫^M C((M ⊗ Z ⊗ M*) ⊗ R ⊗ T, Q)

which moves a residual from the middle of a word to the front:

* `Θ  [K | χ] = [R ⊗ K | χ ∘ c]`, where `c` contracts `R' ⊗ R` with `ε_R`;
* `Θ' [M | φ] = [L ⊗ M | φ ∘ e]`, where `e` contracts `R ⊗ L` with `ε_L`.

As in `Tube.lean`, a representative carries its residual together with a chosen
dual, and the relation slides a morphism of residuals across, acting on the
duals through its mate.

Main results:
* `mid_front_equiv : Mid R Z T Q ≃ Front R Z T Q` — the bijection;
* `PreMid.toFront_restrict` — naturality in `R` (for a morphism `r` and its mate);
* `PreMid.toFront_preZ`, `PreMid.toFront_preT`, `PreMid.toFront_post` — naturality
  in `Z`, `T` and `Q`.

The naturality statements are proved on representatives.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Logic.Equiv.Defs
import TubeCategories.Tube

set_option linter.unusedSimpArgs false

open CategoryTheory MonoidalCategory

namespace OpticsTube

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Mates -/

/-- If `n` is the mate of `m`, then `n ▷ Y` is the mate of `X ◁ m`. -/
theorem mate_whiskerLeft (X Y : C) [ExactPairing X Y] {M M' D D' : C} [ExactPairing M D]
    [ExactPairing M' D'] (m : M ⟶ M') (n : D' ⟶ D) (h : η_ M D ≫ m ▷ D = η_ M' D' ≫ M' ◁ n) :
    η_ (X ⊗ M) (D ⊗ Y) ≫ (X ◁ m) ▷ (D ⊗ Y) = η_ (X ⊗ M') (D' ⊗ Y) ≫ (X ⊗ M') ◁ (n ▷ Y) := by
  calc
    _ = η_ X Y ⊗≫ (X ◁ (η_ M D ≫ m ▷ D)) ▷ Y ⊗≫ 𝟙 _ := by rw [coev_tensor]; monoidal
    _ = η_ X Y ⊗≫ (X ◁ (η_ M' D' ≫ M' ◁ n)) ▷ Y ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by rw [coev_tensor]; monoidal

/-- The mate of `η_L ⊗ K : K ⟶ L ⊗ R ⊗ K` is `D ⊗ ε_R : D ⊗ R' ⊗ R ⟶ D`. -/
theorem mate_coev (L R R' : C) [ExactPairing L R] [ExactPairing R R'] (K D : C)
    [ExactPairing K D] :
    η_ K D ≫ ((λ_ K).inv ≫ η_ L R ▷ K ≫ (α_ L R K).hom) ▷ D =
      η_ (L ⊗ (R ⊗ K)) ((D ⊗ R') ⊗ R) ≫
        (L ⊗ (R ⊗ K)) ◁ ((α_ D R' R).hom ≫ D ◁ ε_ R R' ≫ (ρ_ D).hom) := by
  symm
  calc
    _ = η_ L R ⊗≫ L ◁ (η_ R R' ▷ R) ⊗≫
          L ◁ ((R ◁ η_ K D) ▷ (R' ⊗ R) ≫ (R ⊗ (K ⊗ D)) ◁ ε_ R R') ⊗≫ 𝟙 _ := by
      simp only [coev_tensor]; monoidal
    _ = η_ L R ⊗≫ L ◁ (η_ R R' ▷ R) ⊗≫
          L ◁ ((R ⊗ 𝟙_ C) ◁ ε_ R R' ≫ (R ◁ η_ K D) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = η_ L R ⊗≫ L ◁ (η_ R R' ▷ R ⊗≫ R ◁ ε_ R R') ⊗≫ (L ⊗ R) ◁ η_ K D ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ L R ▷ 𝟙_ C ≫ (L ⊗ R) ◁ η_ K D) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ K D ≫ η_ L R ▷ (K ⊗ D)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- The mate of `ε_L ⊗ M : R ⊗ L ⊗ M ⟶ M` is `D ⊗ η_R : D ⟶ D ⊗ R ⊗ R'`. -/
theorem mate_eval (L R R' : C) [ExactPairing L R] [ExactPairing R R'] (M D : C)
    [ExactPairing M D] :
    η_ (R ⊗ (L ⊗ M)) ((D ⊗ R) ⊗ R') ≫
        ((α_ R L M).inv ≫ ε_ L R ▷ M ≫ (λ_ M).hom) ▷ ((D ⊗ R) ⊗ R') =
      η_ M D ≫ M ◁ ((ρ_ D).inv ≫ D ◁ η_ R R' ≫ (α_ D R R').inv) := by
  calc
    _ = η_ R R' ⊗≫ (R ◁ η_ L R) ▷ R' ⊗≫
          ((R ⊗ L) ◁ (η_ M D ▷ R) ≫ ε_ L R ▷ ((M ⊗ D) ⊗ R)) ▷ R' ⊗≫ 𝟙 _ := by
      simp only [coev_tensor]; monoidal
    _ = η_ R R' ⊗≫ (R ◁ η_ L R) ▷ R' ⊗≫
          (ε_ L R ▷ (𝟙_ C ⊗ R) ≫ 𝟙_ C ◁ (η_ M D ▷ R)) ▷ R' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = η_ R R' ⊗≫ (R ◁ η_ L R ⊗≫ ε_ L R ▷ R) ▷ R' ⊗≫ (η_ M D ▷ R) ▷ R' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ R R' ≫ η_ M D ▷ (R ⊗ R')) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (η_ M D ▷ 𝟙_ C ≫ (M ⊗ D) ◁ η_ R R') ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- If `g` is the mate of `f`, then `D ◁ g` is the mate of `f ▷ K`. -/
theorem mate_whiskerRight {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y)
    (g : Y' ⟶ X') (h : η_ X X' ≫ f ▷ X' = η_ Y Y' ≫ Y ◁ g) (K D : C) [ExactPairing K D] :
    η_ (X ⊗ K) (D ⊗ X') ≫ (f ▷ K) ▷ (D ⊗ X') = η_ (Y ⊗ K) (D ⊗ Y') ≫ (Y ⊗ K) ◁ (D ◁ g) := by
  calc
    _ = η_ X X' ⊗≫ (X ◁ η_ K D ≫ f ▷ (K ⊗ D)) ▷ X' ⊗≫ 𝟙 _ := by rw [coev_tensor]; monoidal
    _ = η_ X X' ⊗≫ (f ▷ 𝟙_ C ≫ Y ◁ η_ K D) ▷ X' ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = (η_ X X' ≫ f ▷ X') ⊗≫ (Y ◁ η_ K D) ▷ X' ⊗≫ 𝟙 _ := by monoidal
    _ = (η_ Y Y' ≫ Y ◁ g) ⊗≫ (Y ◁ η_ K D) ▷ X' ⊗≫ 𝟙 _ := by rw [h]
    _ = η_ Y Y' ⊗≫ ((Y ⊗ 𝟙_ C) ◁ g ≫ (Y ◁ η_ K D) ▷ X') ⊗≫ 𝟙 _ := by monoidal
    _ = η_ Y Y' ⊗≫ ((Y ◁ η_ K D) ▷ Y' ≫ (Y ⊗ K ⊗ D) ◁ g) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by rw [coev_tensor]; monoidal

/-- The mate condition in evaluation form follows from the one in coevaluation
form. -/
theorem mate_ev {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y)
    (g : Y' ⟶ X') (h : η_ X X' ≫ f ▷ X' = η_ Y Y' ≫ Y ◁ g) :
    g ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y' := by
  have e₁ : 𝟙 (Y' ⊗ X) ⊗≫ Y' ◁ ((η_ Y Y' ≫ Y ◁ g) ▷ X) ⊗≫ ε_ Y Y' ▷ (X' ⊗ X) ⊗≫ ε_ X X' =
      g ▷ X ≫ ε_ X X' := by
    calc
      _ = 𝟙 _ ⊗≫ Y' ◁ (η_ Y Y' ▷ X) ⊗≫
            ((Y' ⊗ Y) ◁ (g ▷ X) ≫ ε_ Y Y' ▷ (X' ⊗ X)) ⊗≫ ε_ X X' := by
        monoidal
      _ = 𝟙 _ ⊗≫ Y' ◁ (η_ Y Y' ▷ X) ⊗≫
            (ε_ Y Y' ▷ (Y' ⊗ X) ≫ 𝟙_ C ◁ (g ▷ X)) ⊗≫ ε_ X X' := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ▷ X ⊗≫ g ▷ X ≫ ε_ X X' := by monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have e₂ : 𝟙 (Y' ⊗ X) ⊗≫ Y' ◁ ((η_ X X' ≫ f ▷ X') ▷ X) ⊗≫ ε_ Y Y' ▷ (X' ⊗ X) ⊗≫ ε_ X X' =
      Y' ◁ f ≫ ε_ Y Y' := by
    calc
      _ = 𝟙 _ ⊗≫ Y' ◁ ((η_ X X' ≫ f ▷ X') ▷ X) ⊗≫
            (ε_ Y Y' ▷ (X' ⊗ X) ≫ 𝟙_ C ◁ ε_ X X') ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ Y' ◁ ((η_ X X' ≫ f ▷ X') ▷ X) ⊗≫
            ((Y' ⊗ Y) ◁ ε_ X X' ≫ ε_ Y Y' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ Y' ◁ (η_ X X' ▷ X) ⊗≫
            Y' ◁ (f ▷ (X' ⊗ X) ≫ Y ◁ ε_ X X') ⊗≫ ε_ Y Y' := by
        monoidal
      _ = 𝟙 _ ⊗≫ Y' ◁ (η_ X X' ▷ X) ⊗≫
            Y' ◁ (X ◁ ε_ X X' ≫ f ▷ 𝟙_ C) ⊗≫ ε_ Y Y' := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ Y' ◁ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ⊗≫ Y' ◁ f ≫ ε_ Y Y' := by monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [← e₁, ← e₂, h]

/-! ### The two coends -/

/-- A representative of an element of `∫^K C(R ⊗ (K ⊗ Z ⊗ K*) ⊗ T, Q)`: the
residual `K` sits in the middle of the word. -/
structure PreMid (R Z T Q : C) where
  /-- the residual -/
  K : C
  /-- its chosen right dual -/
  D : C
  /-- the duality data -/
  [pairing : ExactPairing K D]
  /-- the morphism -/
  χ : (R ⊗ ((K ⊗ Z) ⊗ D)) ⊗ T ⟶ Q

attribute [instance] PreMid.pairing

/-- A representative of an element of `∫^M C((M ⊗ Z ⊗ M*) ⊗ R ⊗ T, Q)`: the
residual `M` sits in front. -/
structure PreFront (R Z T Q : C) where
  /-- the residual -/
  M : C
  /-- its chosen right dual -/
  D : C
  /-- the duality data -/
  [pairing : ExactPairing M D]
  /-- the morphism -/
  φ : (((M ⊗ Z) ⊗ D) ⊗ R) ⊗ T ⟶ Q

attribute [instance] PreFront.pairing

section

variable {R Z T Q : C}

/-- Build a representative from explicit data. -/
abbrev PreMid.of (K D : C) [ExactPairing K D] (χ : (R ⊗ ((K ⊗ Z) ⊗ D)) ⊗ T ⟶ Q) :
    PreMid R Z T Q :=
  { K := K, D := D, χ := χ }

/-- Build a representative from explicit data. -/
abbrev PreFront.of (M D : C) [ExactPairing M D] (φ : (((M ⊗ Z) ⊗ D) ⊗ R) ⊗ T ⟶ Q) :
    PreFront R Z T Q :=
  { M := M, D := D, φ := φ }

/-- The coend relation for a residual in the middle. -/
inductive PreMid.Rel : PreMid R Z T Q → PreMid R Z T Q → Prop
  | slide {K K' D D' : C} [ExactPairing K D] [ExactPairing K' D'] (k : K ⟶ K') (n : D' ⟶ D)
      (h : η_ K D ≫ k ▷ D = η_ K' D' ≫ K' ◁ n) (ψ : (R ⊗ ((K' ⊗ Z) ⊗ D)) ⊗ T ⟶ Q) :
      Rel (PreMid.of K D ((R ◁ ((k ▷ Z) ▷ D)) ▷ T ≫ ψ))
        (PreMid.of K' D' ((R ◁ ((K' ⊗ Z) ◁ n)) ▷ T ≫ ψ))

/-- The coend relation for a residual in front. -/
inductive PreFront.Rel : PreFront R Z T Q → PreFront R Z T Q → Prop
  | slide {M M' D D' : C} [ExactPairing M D] [ExactPairing M' D'] (m : M ⟶ M') (n : D' ⟶ D)
      (h : η_ M D ≫ m ▷ D = η_ M' D' ≫ M' ◁ n) (ψ : (((M' ⊗ Z) ⊗ D) ⊗ R) ⊗ T ⟶ Q) :
      Rel (PreFront.of M D ((((m ▷ Z) ▷ D) ▷ R) ▷ T ≫ ψ))
        (PreFront.of M' D' ((((M' ⊗ Z) ◁ n) ▷ R) ▷ T ≫ ψ))

theorem PreMid.Rel.of_eq {K K' D D' : C} [ExactPairing K D] [ExactPairing K' D']
    (k : K ⟶ K') (n : D' ⟶ D) (h : η_ K D ≫ k ▷ D = η_ K' D' ≫ K' ◁ n)
    (ψ : (R ⊗ ((K' ⊗ Z) ⊗ D)) ⊗ T ⟶ Q) {χ : (R ⊗ ((K ⊗ Z) ⊗ D)) ⊗ T ⟶ Q}
    {χ' : (R ⊗ ((K' ⊗ Z) ⊗ D')) ⊗ T ⟶ Q} (hχ : χ = (R ◁ ((k ▷ Z) ▷ D)) ▷ T ≫ ψ)
    (hχ' : χ' = (R ◁ ((K' ⊗ Z) ◁ n)) ▷ T ≫ ψ) :
    PreMid.Rel (PreMid.of K D χ) (PreMid.of K' D' χ') := by
  subst hχ; subst hχ'; exact PreMid.Rel.slide k n h ψ

theorem PreFront.Rel.of_eq {M M' D D' : C} [ExactPairing M D] [ExactPairing M' D']
    (m : M ⟶ M') (n : D' ⟶ D) (h : η_ M D ≫ m ▷ D = η_ M' D' ≫ M' ◁ n)
    (ψ : (((M' ⊗ Z) ⊗ D) ⊗ R) ⊗ T ⟶ Q) {φ : (((M ⊗ Z) ⊗ D) ⊗ R) ⊗ T ⟶ Q}
    {φ' : (((M' ⊗ Z) ⊗ D') ⊗ R) ⊗ T ⟶ Q} (hφ : φ = (((m ▷ Z) ▷ D) ▷ R) ▷ T ≫ ψ)
    (hφ' : φ' = (((M' ⊗ Z) ◁ n) ▷ R) ▷ T ≫ ψ) :
    PreFront.Rel (PreFront.of M D φ) (PreFront.of M' D' φ') := by
  subst hφ; subst hφ'; exact PreFront.Rel.slide m n h ψ

end

/-- The coend `∫^K C(R ⊗ (K ⊗ Z ⊗ K*) ⊗ T, Q)` over dualisable `K`. -/
def Mid (R Z T Q : C) : Type max u v :=
  Quot (PreMid.Rel (R := R) (Z := Z) (T := T) (Q := Q))

/-- The coend `∫^M C((M ⊗ Z ⊗ M*) ⊗ R ⊗ T, Q)` over dualisable `M`. -/
def Front (R Z T Q : C) : Type max u v :=
  Quot (PreFront.Rel (R := R) (Z := Z) (T := T) (Q := Q))

/-! ### The two maps -/

section Maps

variable {R Z T Q : C}

/-- `Θ` on representatives: `[K | χ] ↦ [R ⊗ K | χ ∘ c]`. -/
def PreMid.toFront (R' : C) [ExactPairing R R'] (p : PreMid R Z T Q) : PreFront R Z T Q :=
  PreFront.of (R ⊗ p.K) (p.D ⊗ R')
    (𝟙 _ ⊗≫ ((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R R') ▷ T ⊗≫ p.χ)

/-- `Θ'` on representatives: `[M | φ] ↦ [L ⊗ M | φ ∘ e]`. -/
def PreFront.toMid (L : C) [ExactPairing L R] (p : PreFront R Z T Q) : PreMid R Z T Q :=
  PreMid.of (L ⊗ p.M) (p.D ⊗ R)
    (𝟙 _ ⊗≫ (ε_ L R ▷ (((p.M ⊗ Z) ⊗ p.D) ⊗ R)) ▷ T ⊗≫ p.φ)

theorem PreMid.toFront_of (R' : C) [ExactPairing R R'] (K D : C) [ExactPairing K D]
    (χ : (R ⊗ ((K ⊗ Z) ⊗ D)) ⊗ T ⟶ Q) :
    (PreMid.of K D χ).toFront R' =
      PreFront.of (R ⊗ K) (D ⊗ R') (𝟙 _ ⊗≫ ((R ⊗ ((K ⊗ Z) ⊗ D)) ◁ ε_ R R') ▷ T ⊗≫ χ) :=
  rfl

theorem PreFront.toMid_of (L : C) [ExactPairing L R] (M D : C) [ExactPairing M D]
    (φ : (((M ⊗ Z) ⊗ D) ⊗ R) ⊗ T ⟶ Q) :
    (PreFront.of M D φ).toMid L =
      PreMid.of (L ⊗ M) (D ⊗ R) (𝟙 _ ⊗≫ (ε_ L R ▷ (((M ⊗ Z) ⊗ D) ⊗ R)) ▷ T ⊗≫ φ) :=
  rfl

/-- `Θ` respects the coend relation. -/
theorem PreMid.Rel.toFront_eq (R' : C) [ExactPairing R R'] {p p' : PreMid R Z T Q}
    (h : PreMid.Rel p p') :
    (Quot.mk _ (p.toFront R') : Front R Z T Q) = Quot.mk _ (p'.toFront R') := by
  obtain ⟨k, n, h, ψ⟩ := h
  rename_i K K' D D' _ _
  rw [PreMid.toFront_of, PreMid.toFront_of]
  refine Quot.sound (PreFront.Rel.of_eq (R ◁ k) (n ▷ R') (mate_whiskerLeft R R' k n h)
    (𝟙 _ ⊗≫ ((R ⊗ ((K' ⊗ Z) ⊗ D)) ◁ ε_ R R') ▷ T ⊗≫ ψ) ?_ ?_)
  · calc
      _ = 𝟙 _ ⊗≫ ((R ⊗ ((K ⊗ Z) ⊗ D)) ◁ ε_ R R' ≫ (R ◁ ((k ▷ Z) ▷ D)) ▷ 𝟙_ C) ▷ T ⊗≫ ψ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((R ◁ ((k ▷ Z) ▷ D)) ▷ (R' ⊗ R) ≫
            (R ⊗ ((K' ⊗ Z) ⊗ D)) ◁ ε_ R R') ▷ T ⊗≫ ψ := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  · calc
      _ = 𝟙 _ ⊗≫ ((R ⊗ ((K' ⊗ Z) ⊗ D')) ◁ ε_ R R' ≫
            (R ◁ ((K' ⊗ Z) ◁ n)) ▷ 𝟙_ C) ▷ T ⊗≫ ψ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((R ◁ ((K' ⊗ Z) ◁ n)) ▷ (R' ⊗ R) ≫
            (R ⊗ ((K' ⊗ Z) ⊗ D)) ◁ ε_ R R') ▷ T ⊗≫ ψ := by
        rw [whisker_exchange]
      _ = _ := by monoidal

/-- `Θ'` respects the coend relation. -/
theorem PreFront.Rel.toMid_eq (L : C) [ExactPairing L R] {p p' : PreFront R Z T Q}
    (h : PreFront.Rel p p') :
    (Quot.mk _ (p.toMid L) : Mid R Z T Q) = Quot.mk _ (p'.toMid L) := by
  obtain ⟨m, n, h, ψ⟩ := h
  rename_i M M' D D' _ _
  rw [PreFront.toMid_of, PreFront.toMid_of]
  refine Quot.sound (PreMid.Rel.of_eq (L ◁ m) (n ▷ R) (mate_whiskerLeft L R m n h)
    (𝟙 _ ⊗≫ (ε_ L R ▷ (((M' ⊗ Z) ⊗ D) ⊗ R)) ▷ T ⊗≫ ψ) ?_ ?_)
  · calc
      _ = 𝟙 _ ⊗≫ (ε_ L R ▷ (((M ⊗ Z) ⊗ D) ⊗ R) ≫
            𝟙_ C ◁ (((m ▷ Z) ▷ D) ▷ R)) ▷ T ⊗≫ ψ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((R ⊗ L) ◁ (((m ▷ Z) ▷ D) ▷ R) ≫
            ε_ L R ▷ (((M' ⊗ Z) ⊗ D) ⊗ R)) ▷ T ⊗≫ ψ := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (ε_ L R ▷ (((M' ⊗ Z) ⊗ D') ⊗ R) ≫
            𝟙_ C ◁ (((M' ⊗ Z) ◁ n) ▷ R)) ▷ T ⊗≫ ψ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((R ⊗ L) ◁ (((M' ⊗ Z) ◁ n) ▷ R) ≫
            ε_ L R ▷ (((M' ⊗ Z) ⊗ D) ⊗ R)) ▷ T ⊗≫ ψ := by
        rw [whisker_exchange]
      _ = _ := by monoidal

/-- `Θ' ∘ Θ = id` on representatives. -/
theorem PreMid.toMid_toFront (L R' : C) [ExactPairing L R] [ExactPairing R R']
    (p : PreMid R Z T Q) :
    (Quot.mk _ ((p.toFront R').toMid L) : Mid R Z T Q) = Quot.mk _ p := by
  rw [PreMid.toFront, PreFront.toMid_of]
  refine (Quot.sound (PreMid.Rel.of_eq (K := p.K) (D := p.D) (K' := L ⊗ (R ⊗ p.K))
    (D' := (p.D ⊗ R') ⊗ R)
    ((λ_ p.K).inv ≫ η_ L R ▷ p.K ≫ (α_ L R p.K).hom)
    ((α_ p.D R' R).hom ≫ p.D ◁ ε_ R R' ≫ (ρ_ p.D).hom)
    (mate_coev L R R' p.K p.D)
    (𝟙 _ ⊗≫ (ε_ L R ▷ (R ⊗ ((p.K ⊗ Z) ⊗ p.D))) ▷ T ⊗≫ p.χ) ?_ ?_)).symm
  · symm
    calc
      _ = 𝟙 _ ⊗≫ ((R ◁ η_ L R ⊗≫ ε_ L R ▷ R) ▷ ((p.K ⊗ Z) ⊗ p.D)) ▷ T ⊗≫ p.χ := by
        monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (ε_ L R ▷ ((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ⊗ (R' ⊗ R)) ≫
            𝟙_ C ◁ ((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R R')) ▷ T ⊗≫ p.χ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((R ⊗ L) ◁ ((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R R') ≫
            ε_ L R ▷ ((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ⊗ 𝟙_ C)) ▷ T ⊗≫ p.χ := by
        rw [whisker_exchange]
      _ = _ := by monoidal

/-- `Θ ∘ Θ' = id` on representatives. -/
theorem PreFront.toFront_toMid (L R' : C) [ExactPairing L R] [ExactPairing R R']
    (p : PreFront R Z T Q) :
    (Quot.mk _ ((p.toMid L).toFront R') : Front R Z T Q) = Quot.mk _ p := by
  rw [PreFront.toMid, PreMid.toFront_of]
  refine Quot.sound (PreFront.Rel.of_eq (M := R ⊗ (L ⊗ p.M)) (D := (p.D ⊗ R) ⊗ R')
    (M' := p.M) (D' := p.D)
    ((α_ R L p.M).inv ≫ ε_ L R ▷ p.M ≫ (λ_ p.M).hom)
    ((ρ_ p.D).inv ≫ p.D ◁ η_ R R' ≫ (α_ p.D R R').inv)
    (mate_eval L R R' p.M p.D)
    (𝟙 _ ⊗≫ ((((p.M ⊗ Z) ⊗ p.D) ⊗ R) ◁ ε_ R R') ▷ T ⊗≫ p.φ) ?_ ?_)
  · calc
      _ = 𝟙 _ ⊗≫ ((R ⊗ L) ◁ ((((p.M ⊗ Z) ⊗ p.D) ⊗ R) ◁ ε_ R R') ≫
            ε_ L R ▷ ((((p.M ⊗ Z) ⊗ p.D) ⊗ R) ⊗ 𝟙_ C)) ▷ T ⊗≫ p.φ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (ε_ L R ▷ ((((p.M ⊗ Z) ⊗ p.D) ⊗ R) ⊗ (R' ⊗ R)) ≫
            𝟙_ C ◁ ((((p.M ⊗ Z) ⊗ p.D) ⊗ R) ◁ ε_ R R')) ▷ T ⊗≫ p.φ := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  · symm
    calc
      _ = 𝟙 _ ⊗≫ (((p.M ⊗ Z) ⊗ p.D) ◁ (η_ R R' ▷ R ⊗≫ R ◁ ε_ R R')) ▷ T ⊗≫ p.φ := by
        monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Maps

/-! ### The absorption lemma -/

/-- **The absorption lemma.**  If `R` has a left dual `L` and a right dual `R'`,
a residual can be moved from the middle of a word to the front:
`∫^K C(R ⊗ (K ⊗ Z ⊗ K*) ⊗ T, Q) ≃ ∫^M C((M ⊗ Z ⊗ M*) ⊗ R ⊗ T, Q)`. -/
def mid_front_equiv (L R R' : C) [ExactPairing L R] [ExactPairing R R'] (Z T Q : C) :
    Mid R Z T Q ≃ Front R Z T Q where
  toFun := Quot.lift (fun p => (Quot.mk _ (p.toFront R') : Front R Z T Q))
    (fun _ _ h => h.toFront_eq R')
  invFun := Quot.lift (fun p => (Quot.mk _ (p.toMid L) : Mid R Z T Q))
    (fun _ _ h => h.toMid_eq L)
  left_inv := by
    rintro ⟨p⟩
    exact PreMid.toMid_toFront L R' p
  right_inv := by
    rintro ⟨p⟩
    exact PreFront.toFront_toMid L R' p

/-- The absorption lemma for an object with chosen left and right duals. -/
def mid_front_equiv_dual (R : C) [HasLeftDual R] [HasRightDual R] (Z T Q : C) :
    Mid R Z T Q ≃ Front R Z T Q :=
  mid_front_equiv (ᘁR) R (Rᘁ) Z T Q

/-! ### Naturality -/

section Naturality

theorem PreFront.of_congr {R Z T Q M D : C} [ExactPairing M D]
    {φ φ' : (((M ⊗ Z) ⊗ D) ⊗ R) ⊗ T ⟶ Q} (h : φ = φ') :
    (PreFront.of M D φ : PreFront R Z T Q) = PreFront.of M D φ' := by
  rw [h]

variable {R R₁ R₂ Z Z' T T' Q Q' : C}

/-- Restriction along `r : R₁ ⟶ R₂` on the left-hand side. -/
def PreMid.restrict (r : R₁ ⟶ R₂) (p : PreMid R₂ Z T Q) : PreMid R₁ Z T Q :=
  PreMid.of p.K p.D ((r ▷ ((p.K ⊗ Z) ⊗ p.D)) ▷ T ≫ p.χ)

/-- Restriction along `r : R₁ ⟶ R₂` on the right-hand side. -/
def PreFront.restrict (r : R₁ ⟶ R₂) (p : PreFront R₂ Z T Q) : PreFront R₁ Z T Q :=
  PreFront.of p.M p.D ((((p.M ⊗ Z) ⊗ p.D) ◁ r) ▷ T ≫ p.φ)

theorem PreFront.restrict_of (r : R₁ ⟶ R₂) (M D : C) [ExactPairing M D]
    (φ : (((M ⊗ Z) ⊗ D) ⊗ R₂) ⊗ T ⟶ Q) :
    (PreFront.of M D φ).restrict r = PreFront.of M D ((((M ⊗ Z) ⊗ D) ◁ r) ▷ T ≫ φ) :=
  rfl

/-- **Naturality of `Θ` in `R`.**  For `r : R₁ ⟶ R₂` with mate `r' : R₂' ⟶ R₁'`,
restricting along `r` and then applying `Θ` gives the same class as applying
`Θ` and then restricting. -/
theorem PreMid.toFront_restrict (R₁' R₂' : C) [ExactPairing R₁ R₁'] [ExactPairing R₂ R₂']
    (r : R₁ ⟶ R₂) (r' : R₂' ⟶ R₁') (hr : η_ R₁ R₁' ≫ r ▷ R₁' = η_ R₂ R₂' ≫ R₂ ◁ r')
    (p : PreMid R₂ Z T Q) :
    (Quot.mk _ ((p.restrict r).toFront R₁') : Front R₁ Z T Q) =
      Quot.mk _ ((p.toFront R₂').restrict r) := by
  rw [PreMid.restrict, PreMid.toFront_of, PreMid.toFront, PreFront.restrict_of]
  refine Quot.sound (PreFront.Rel.of_eq (r ▷ p.K) (p.D ◁ r')
    (mate_whiskerRight r r' hr p.K p.D)
    (𝟙 _ ⊗≫ ((R₂ ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R₁ R₁') ▷ T ⊗≫ p.χ) ?_ ?_)
  · calc
      _ = 𝟙 _ ⊗≫ ((R₁ ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R₁ R₁' ≫
            (r ▷ ((p.K ⊗ Z) ⊗ p.D)) ▷ 𝟙_ C) ▷ T ⊗≫ p.χ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((r ▷ ((p.K ⊗ Z) ⊗ p.D)) ▷ (R₁' ⊗ R₁) ≫
            (R₂ ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R₁ R₁') ▷ T ⊗≫ p.χ := by
        rw [whisker_exchange]
      _ = _ := by monoidal
  · calc
      _ = 𝟙 _ ⊗≫ ((R₂ ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ (R₂' ◁ r ≫ ε_ R₂ R₂')) ▷ T ⊗≫ p.χ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ((R₂ ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ (r' ▷ R₁ ≫ ε_ R₁ R₁')) ▷ T ⊗≫ p.χ := by
        rw [mate_ev r r' hr]
      _ = _ := by monoidal

/-- Post-composition with `q : Q ⟶ Q'` on the left-hand side. -/
def PreMid.post (p : PreMid R Z T Q) (q : Q ⟶ Q') : PreMid R Z T Q' :=
  PreMid.of p.K p.D (p.χ ≫ q)

/-- Post-composition with `q : Q ⟶ Q'` on the right-hand side. -/
def PreFront.post (p : PreFront R Z T Q) (q : Q ⟶ Q') : PreFront R Z T Q' :=
  PreFront.of p.M p.D (p.φ ≫ q)

/-- Naturality of `Θ` in `Q`. -/
theorem PreMid.toFront_post (R' : C) [ExactPairing R R'] (p : PreMid R Z T Q) (q : Q ⟶ Q') :
    (p.post q).toFront R' = (p.toFront R').post q := by
  rw [PreMid.post, PreMid.toFront_of, PreMid.toFront]
  refine PreFront.of_congr ?_
  monoidal

/-- Pre-composition with `t : T' ⟶ T` on the left-hand side. -/
def PreMid.preT (t : T' ⟶ T) (p : PreMid R Z T Q) : PreMid R Z T' Q :=
  PreMid.of p.K p.D ((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ t ≫ p.χ)

/-- Pre-composition with `t : T' ⟶ T` on the right-hand side. -/
def PreFront.preT (t : T' ⟶ T) (p : PreFront R Z T Q) : PreFront R Z T' Q :=
  PreFront.of p.M p.D ((((p.M ⊗ Z) ⊗ p.D) ⊗ R) ◁ t ≫ p.φ)

/-- Naturality of `Θ` in `T`. -/
theorem PreMid.toFront_preT (R' : C) [ExactPairing R R'] (t : T' ⟶ T) (p : PreMid R Z T Q) :
    (p.preT t).toFront R' = (p.toFront R').preT t := by
  rw [PreMid.preT, PreMid.toFront_of, PreMid.toFront]
  refine PreFront.of_congr ?_
  calc
    _ = 𝟙 _ ⊗≫ (((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R R') ▷ T' ≫
          ((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ⊗ 𝟙_ C) ◁ t) ⊗≫ p.χ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ⊗ (R' ⊗ R)) ◁ t ≫
          ((R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R R') ▷ T) ⊗≫ p.χ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

/-- Pre-composition with `z : Z' ⟶ Z` on the left-hand side. -/
def PreMid.preZ (z : Z' ⟶ Z) (p : PreMid R Z T Q) : PreMid R Z' T Q :=
  PreMid.of p.K p.D ((R ◁ ((p.K ◁ z) ▷ p.D)) ▷ T ≫ p.χ)

/-- Pre-composition with `z : Z' ⟶ Z` on the right-hand side. -/
def PreFront.preZ (z : Z' ⟶ Z) (p : PreFront R Z T Q) : PreFront R Z' T Q :=
  PreFront.of p.M p.D ((((p.M ◁ z) ▷ p.D) ▷ R) ▷ T ≫ p.φ)

/-- Naturality of `Θ` in `Z`. -/
theorem PreMid.toFront_preZ (R' : C) [ExactPairing R R'] (z : Z' ⟶ Z) (p : PreMid R Z T Q) :
    (p.preZ z).toFront R' = (p.toFront R').preZ z := by
  rw [PreMid.preZ, PreMid.toFront_of, PreMid.toFront]
  refine PreFront.of_congr ?_
  calc
    _ = 𝟙 _ ⊗≫ ((R ⊗ ((p.K ⊗ Z') ⊗ p.D)) ◁ ε_ R R' ≫
          (R ◁ ((p.K ◁ z) ▷ p.D)) ▷ 𝟙_ C) ▷ T ⊗≫ p.χ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((R ◁ ((p.K ◁ z) ▷ p.D)) ▷ (R' ⊗ R) ≫
          (R ⊗ ((p.K ⊗ Z) ⊗ p.D)) ◁ ε_ R R') ▷ T ⊗≫ p.χ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

end Naturality

end OpticsTube
