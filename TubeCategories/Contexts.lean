/-
Monoidal contexts over an arbitrary monoidal category.

For a monoidal category `C`, a (two-sided) context from `(A, B)` to `(X, Y)` is
a pair of morphisms

    f : A ⟶ (M ⊗ X) ⊗ N,      g : (M ⊗ Y) ⊗ N ⟶ B

sharing residuals `M` and `N`, modulo sliding morphisms of residuals from one
side to the other (the coend relation).  These are the morphisms of the
Pastro–Street double of `C`, and the monoidal contexts of Earnshaw, Hefford and
Román.

This file sets up the raw data (`PreCtx`), the generating relation
(`PreCtx.Rel`), the hom-sets `Ctx.Hom` as quotients, and proves that contexts
form a category (`instance : Category (Context C)`) for an arbitrary monoidal
category `C`.  No duals are needed here.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Coherence

set_option linter.unusedSimpArgs false

open CategoryTheory MonoidalCategory

namespace OpticsTube

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A representative of a context with outer boundary `(A, B)` and hole `(X, Y)`. -/
structure PreCtx (A B X Y : C) where
  /-- left residual -/
  M : C
  /-- right residual -/
  N : C
  /-- the part before the hole -/
  f : A ⟶ (M ⊗ X) ⊗ N
  /-- the part after the hole -/
  g : (M ⊗ Y) ⊗ N ⟶ B

namespace PreCtx

/-- The generating relation of the coend: a morphism of residuals may be moved
from the first component to the second. -/
inductive Rel {A B X Y : C} : PreCtx A B X Y → PreCtx A B X Y → Prop
  | slide {M M' N N' : C} (m : M ⟶ M') (n : N ⟶ N')
      (f : A ⟶ (M ⊗ X) ⊗ N) (g : (M' ⊗ Y) ⊗ N' ⟶ B) :
      Rel ⟨M', N', f ≫ ((m ▷ X) ⊗ₘ n), g⟩ ⟨M, N, f, ((m ▷ Y) ⊗ₘ n) ≫ g⟩

/-- The identity context: no residuals. -/
def id (X Y : C) : PreCtx X Y X Y where
  M := 𝟙_ C
  N := 𝟙_ C
  f := (ρ_ _).inv ≫ (λ_ X).inv ▷ _
  g := (λ_ Y).hom ▷ _ ≫ (ρ_ _).hom

/-- Composition of representatives: the inner context is plugged into the hole
of the outer one, and residuals are tensored outside-in. -/
def comp {A B X Y U V : C} (p : PreCtx A B X Y) (q : PreCtx X Y U V) :
    PreCtx A B U V where
  M := p.M ⊗ q.M
  N := q.N ⊗ p.N
  f := p.f ≫ (p.M ◁ q.f) ▷ p.N ⊗≫ 𝟙 _
  g := 𝟙 _ ⊗≫ (p.M ◁ q.g) ▷ p.N ≫ p.g

/-- Filling the hole of a context with a morphism of `C`. -/
def fill {A B X Y : C} (p : PreCtx A B X Y) (k : X ⟶ Y) : A ⟶ B :=
  p.f ≫ (p.M ◁ k) ▷ p.N ≫ p.g

/-- Filling the hole is invariant under the coend relation. -/
theorem Rel.fill_eq {A B X Y : C} {p q : PreCtx A B X Y} (h : Rel p q) (k : X ⟶ Y) :
    p.fill k = q.fill k := by
  obtain ⟨m, n, f, g⟩ := h
  simp only [fill, Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, whisker_exchange]

/-- `Rel.slide` with the two composites supplied up to equality. -/
theorem Rel.of_eq {A B X Y M M' N N' : C} (m : M ⟶ M') (n : N ⟶ N')
    (f : A ⟶ (M ⊗ X) ⊗ N) (g : (M' ⊗ Y) ⊗ N' ⟶ B)
    {f' : A ⟶ (M' ⊗ X) ⊗ N'} {g' : (M ⊗ Y) ⊗ N ⟶ B}
    (hf : f' = f ≫ ((m ▷ X) ⊗ₘ n)) (hg : g' = ((m ▷ Y) ⊗ₘ n) ≫ g) :
    Rel ⟨M', N', f', g⟩ ⟨M, N, f, g'⟩ := by
  subst hf; subst hg; exact Rel.slide m n f g

/-- Sliding in the outer context survives composition. -/
theorem Rel.comp_left {A B X Y U V : C} {p p' : PreCtx A B X Y} (h : Rel p p')
    (q : PreCtx X Y U V) : Rel (p.comp q) (p'.comp q) := by
  obtain ⟨m, n, f, g⟩ := h
  rename_i M M' N N'
  have e1 : ((m ▷ X) ⊗ₘ n) ≫ (M' ◁ q.f) ▷ N' = (M ◁ q.f) ▷ N ≫ ((m ▷ _) ⊗ₘ n) := by
    simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, whisker_exchange]
  have e2 : (M ◁ q.g) ▷ N ≫ ((m ▷ Y) ⊗ₘ n) = ((m ▷ _) ⊗ₘ n) ≫ (M' ◁ q.g) ▷ N' := by
    simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, whisker_exchange]
  refine Rel.of_eq (m ▷ q.M) (q.N ◁ n) _ _ ?_ ?_
  · simp only [comp, monoidalComp, Category.assoc]
    rw [reassoc_of% e1]
    simp only [tensorHom_def]
    monoidal
  · simp only [comp, monoidalComp, Category.assoc]
    rw [reassoc_of% e2]
    simp only [tensorHom_def]
    monoidal

/-- Sliding in the inner context survives composition. -/
theorem Rel.comp_right {A B X Y U V : C} (p : PreCtx A B X Y) {q q' : PreCtx X Y U V}
    (h : Rel q q') : Rel (p.comp q) (p.comp q') := by
  obtain ⟨m, n, f, g⟩ := h
  refine Rel.of_eq (p.M ◁ m) (n ▷ p.N) _ _ ?_ ?_
  · simp only [comp, tensorHom_def]
    monoidal
  · simp only [comp, tensorHom_def]
    monoidal

end PreCtx

/-- The hom-set of contexts from `(A, B)` to `(X, Y)`: the coend
`∫^{M,N} C(A, M ⊗ X ⊗ N) × C(M ⊗ Y ⊗ N, B)`. -/
def Ctx.Hom (A B X Y : C) : Type max u v := Quot (PreCtx.Rel (A := A) (B := B) (X := X) (Y := Y))

/-- A context acts on morphisms `X ⟶ Y` by filling the hole. -/
def Ctx.Hom.fill {A B X Y : C} (c : Ctx.Hom A B X Y) (k : X ⟶ Y) : A ⟶ B :=
  Quot.lift (fun p => p.fill k) (fun _ _ h => h.fill_eq k) c

/-- Composition of contexts. -/
def Ctx.Hom.comp {A B X Y U V : C} (c : Ctx.Hom A B X Y) (d : Ctx.Hom X Y U V) :
    Ctx.Hom A B U V :=
  Quot.map₂ PreCtx.comp (fun p _ _ h => PreCtx.Rel.comp_right p h)
    (fun _ _ q h => PreCtx.Rel.comp_left h q) c d

variable (C) in
/-- Objects of the category of monoidal contexts: a pair `(A, B)` of objects of `C`. -/
structure Context where
  /-- the input object -/
  src : C
  /-- the output object -/
  tgt : C

/-- **The category of monoidal contexts** of a monoidal category (the two-sided
Pastro–Street double).  A morphism `(A, B) ⟶ (X, Y)` is a context with outer
boundary `(A, B)` and hole `(X, Y)`. -/
instance : Category (Context C) where
  Hom a x := Ctx.Hom a.src a.tgt x.src x.tgt
  id x := Quot.mk _ (PreCtx.id x.src x.tgt)
  comp c d := c.comp d
  id_comp := by
    rintro ⟨A, B⟩ ⟨X, Y⟩ ⟨p⟩
    refine Quot.sound (PreCtx.Rel.of_eq (λ_ p.M).inv (ρ_ p.N).inv p.f _ ?_ ?_)
    · simp only [PreCtx.comp, PreCtx.id, tensorHom_def]
      monoidal
    · simp only [PreCtx.comp, PreCtx.id, tensorHom_def]
      monoidal
  comp_id := by
    rintro ⟨A, B⟩ ⟨X, Y⟩ ⟨p⟩
    refine Quot.sound (PreCtx.Rel.of_eq (ρ_ p.M).inv (λ_ p.N).inv p.f _ ?_ ?_)
    · simp only [PreCtx.comp, PreCtx.id, tensorHom_def]
      monoidal
    · simp only [PreCtx.comp, PreCtx.id, tensorHom_def]
      monoidal
  assoc := by
    rintro ⟨A, B⟩ ⟨X, Y⟩ ⟨U, V⟩ ⟨S, T⟩ ⟨p⟩ ⟨q⟩ ⟨r⟩
    refine Quot.sound (PreCtx.Rel.of_eq (α_ p.M q.M r.M).inv (α_ r.N q.N p.N).hom _ _ ?_ ?_)
    · simp only [PreCtx.comp, tensorHom_def]
      monoidal
    · simp only [PreCtx.comp, tensorHom_def]
      monoidal

end OpticsTube
