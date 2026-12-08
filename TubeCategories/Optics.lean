/-
One-sided optics and their collapse.

For a monoidal category `C`, a one-sided optic from `(A, B)` to `(X, Y)` is a
pair of morphisms

    f : A ⟶ M ⊗ X,      g : M ⊗ Y ⟶ B

sharing a residual `M`, modulo sliding morphisms of the residual from one side
to the other (the coend relation).

If `X` has a left dual `L` (an exact pairing of `L` and `X`), the residual can
be eliminated: one-sided optics from `(A, B)` to `(X, Y)` are in bijection with
morphisms `(A ⊗ L) ⊗ Y ⟶ B` (`Opt.homEquiv`).  This is the one-sided collapse
of the paper.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Logic.Equiv.Defs

set_option linter.unusedSimpArgs false

open CategoryTheory MonoidalCategory

namespace OpticsTube

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A representative of a one-sided optic with outer boundary `(A, B)` and hole
`(X, Y)`. -/
structure PreOpt (A B X Y : C) where
  /-- the residual -/
  M : C
  /-- the part before the hole -/
  f : A ⟶ M ⊗ X
  /-- the part after the hole -/
  g : M ⊗ Y ⟶ B

namespace PreOpt

variable {A B X Y : C}

/-- The generating relation of the coend: a morphism of residuals may be moved
from the first component to the second. -/
inductive Rel : PreOpt A B X Y → PreOpt A B X Y → Prop
  | slide {M M' : C} (m : M ⟶ M') (f : A ⟶ M ⊗ X) (g : M' ⊗ Y ⟶ B) :
      Rel ⟨M', f ≫ m ▷ X, g⟩ ⟨M, f, m ▷ Y ≫ g⟩

/-- The transpose of `f : A ⟶ M ⊗ X` along the left dual `L` of `X`. -/
def sharp (L : C) [ExactPairing L X] {A M : C} (f : A ⟶ M ⊗ X) : A ⊗ L ⟶ M :=
  f ▷ L ⊗≫ M ◁ ε_ L X ⊗≫ 𝟙 _

theorem sharp_comp (L : C) [ExactPairing L X] {A M M' : C} (f : A ⟶ M ⊗ X) (m : M ⟶ M') :
    sharp L (f ≫ m ▷ X) = sharp L f ≫ m := by
  calc
    _ = f ▷ L ⊗≫ (m ▷ (X ⊗ L) ≫ M' ◁ ε_ L X) ⊗≫ 𝟙 _ := by simp only [sharp]; monoidal
    _ = f ▷ L ⊗≫ (M ◁ ε_ L X ≫ m ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp only [sharp]; monoidal

theorem sharp_precomp (L : C) [ExactPairing L X] {A A' M : C} (a : A' ⟶ A) (f : A ⟶ M ⊗ X) :
    sharp L (a ≫ f) = a ▷ L ≫ sharp L f := by
  simp only [sharp]; monoidal

/-- The morphism `(A ⊗ L) ⊗ Y ⟶ B` of a one-sided optic: the residual is
eliminated using the left dual `L` of `X`. -/
def collapse (L : C) [ExactPairing L X] (p : PreOpt A B X Y) : (A ⊗ L) ⊗ Y ⟶ B :=
  sharp L p.f ▷ Y ≫ p.g

/-- `collapse` is invariant under the coend relation. -/
theorem Rel.collapse_eq (L : C) [ExactPairing L X] {p q : PreOpt A B X Y} (h : Rel p q) :
    p.collapse L = q.collapse L := by
  obtain ⟨m, f, g⟩ := h
  simp only [collapse, sharp_comp, comp_whiskerRight, Category.assoc]

/-- The optic with residual `A ⊗ L` associated with a morphism
`(A ⊗ L) ⊗ Y ⟶ B`. -/
def ofHom (L : C) [ExactPairing L X] (k : (A ⊗ L) ⊗ Y ⟶ B) : PreOpt A B X Y where
  M := A ⊗ L
  f := (ρ_ A).inv ≫ A ◁ η_ L X ≫ (α_ A L X).inv
  g := k

theorem sharp_coev (L : C) [ExactPairing L X] (A : C) :
    sharp L ((ρ_ A).inv ≫ A ◁ η_ L X ≫ (α_ A L X).inv) = 𝟙 (A ⊗ L) := by
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (η_ L X ▷ L ⊗≫ L ◁ ε_ L X) ⊗≫ 𝟙 _ := by simp only [sharp]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

theorem collapse_ofHom (L : C) [ExactPairing L X] (k : (A ⊗ L) ⊗ Y ⟶ B) :
    (ofHom (X := X) L k).collapse L = k := by
  simp only [collapse, ofHom, sharp_coev, id_whiskerRight, Category.id_comp]

/-- Every optic is related to the one obtained from its collapse. -/
theorem rel_ofHom_collapse (L : C) [ExactPairing L X] (p : PreOpt A B X Y) :
    Rel p (ofHom L (p.collapse L)) := by
  have e : ((ρ_ A).inv ≫ A ◁ η_ L X ≫ (α_ A L X).inv) ≫ sharp L p.f ▷ X = p.f := by
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ η_ L X ≫ p.f ▷ (L ⊗ X)) ⊗≫ p.M ◁ (ε_ L X ▷ X) ⊗≫ 𝟙 _ := by
        simp only [sharp]; monoidal
      _ = 𝟙 _ ⊗≫ (p.f ▷ 𝟙_ C ≫ (p.M ⊗ X) ◁ η_ L X) ⊗≫ p.M ◁ (ε_ L X ▷ X) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = p.f ⊗≫ p.M ◁ (X ◁ η_ L X ⊗≫ ε_ L X ▷ X) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have h := Rel.slide (Y := Y) (sharp L p.f) ((ρ_ A).inv ≫ A ◁ η_ L X ≫ (α_ A L X).inv) p.g
  rw [e] at h
  exact h

/-- `collapse` is natural in the output object. -/
theorem collapse_postcomp (L : C) [ExactPairing L X] {B' : C} (p : PreOpt A B X Y) (b : B ⟶ B') :
    (⟨p.M, p.f, p.g ≫ b⟩ : PreOpt A B' X Y).collapse L = p.collapse L ≫ b := by
  simp only [collapse, Category.assoc]

/-- `collapse` is natural in the input object. -/
theorem collapse_precomp (L : C) [ExactPairing L X] {A' : C} (a : A' ⟶ A) (p : PreOpt A B X Y) :
    (⟨p.M, a ≫ p.f, p.g⟩ : PreOpt A' B X Y).collapse L = (a ▷ L) ▷ Y ≫ p.collapse L := by
  simp only [collapse, sharp_precomp, comp_whiskerRight, Category.assoc]

end PreOpt

/-- The hom-set of one-sided optics from `(A, B)` to `(X, Y)`: the coend
`∫^M C(A, M ⊗ X) × C(M ⊗ Y, B)`. -/
def Opt.Hom (A B X Y : C) : Type max u v := Quot (PreOpt.Rel (A := A) (B := B) (X := X) (Y := Y))

/-- **One-sided collapse.**  If `L` is a left dual of `X`, one-sided optics from
`(A, B)` to `(X, Y)` are the same thing as morphisms `(A ⊗ L) ⊗ Y ⟶ B`. -/
def Opt.homEquiv {A B X Y : C} (L : C) [ExactPairing L X] :
    Opt.Hom A B X Y ≃ ((A ⊗ L) ⊗ Y ⟶ B) where
  toFun := Quot.lift (fun p => p.collapse L) (fun _ _ h => h.collapse_eq L)
  invFun k := Quot.mk _ (PreOpt.ofHom L k)
  left_inv := by
    rintro ⟨p⟩
    exact (Quot.sound (PreOpt.rel_ofHom_collapse L p)).symm
  right_inv k := PreOpt.collapse_ofHom L k

/-- The one-sided collapse for an object with a chosen left dual:
`Opt((A, B), (X, Y)) ≃ C(A ⊗ ᘁX ⊗ Y, B)`. -/
def Opt.homEquivLeftDual {A B X Y : C} [HasLeftDual X] :
    Opt.Hom A B X Y ≃ ((A ⊗ ᘁX) ⊗ Y ⟶ B) :=
  Opt.homEquiv (ᘁX)

end OpticsTube
