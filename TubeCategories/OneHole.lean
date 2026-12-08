/-
The one-hole theorem: for a monoidal category in which every object has a
right dual, the functor

    Γ = tubeToCtx : Tube C ⥤ (Context C)ᵒᵖ,   Z ↦ (𝟙, Z),   [M | φ] ↦ ⟨M, M* | η_M, φ⟩

is an equivalence of categories.  Its inverse on objects is `(X, Y) ↦ Y ⊗ X*`.

* `Ctx.Hom.toTube` is the inverse of `Γ` on hom-sets;
* `Context.unitIso` is the isomorphism `(A, B) ≅ (𝟙, B ⊗ A*)` of contexts;
* `tubeToCtx_isEquivalence` is the theorem.
-/
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.EssentialImage
import TubeCategories.Tube

set_option linter.unusedSimpArgs false

open CategoryTheory MonoidalCategory Opposite

namespace OpticsTube

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Flat

variable [RightRigidCategory C]

/-- The transpose of `f : 𝟙 ⟶ M ⊗ N` to a morphism `M* ⟶ N`. -/
def flat {M N : C} (f : 𝟙_ C ⟶ (M ⊗ 𝟙_ C) ⊗ N) : Mᘁ ⟶ N :=
  𝟙 _ ⊗≫ Mᘁ ◁ f ⊗≫ ε_ M Mᘁ ▷ N ⊗≫ 𝟙 _

/-- Transposing back: `(M ⊗ f♭) ∘ η_M = f`. -/
theorem coev_flat {M N : C} (f : 𝟙_ C ⟶ (M ⊗ 𝟙_ C) ⊗ N) :
    η_ M Mᘁ ≫ M ◁ flat f = f ≫ (ρ_ M).hom ▷ N := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ M Mᘁ ▷ 𝟙_ C ≫ (M ⊗ Mᘁ) ◁ f) ⊗≫ M ◁ ε_ M Mᘁ ▷ N ⊗≫ 𝟙 _ := by
      simp only [flat]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ η_ M Mᘁ ▷ ((M ⊗ 𝟙_ C) ⊗ N)) ⊗≫ M ◁ ε_ M Mᘁ ▷ N ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = f ⊗≫ (η_ M Mᘁ ▷ M ⊗≫ M ◁ ε_ M Mᘁ) ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- `flat` turns sliding along `m` into the mate of `m`. -/
theorem flat_slide {M M' N N' : C} (m : M ⟶ M') (n : N ⟶ N')
    (f : 𝟙_ C ⟶ (M ⊗ 𝟙_ C) ⊗ N) :
    flat (f ≫ ((m ▷ 𝟙_ C) ⊗ₘ n)) = mᘁ ≫ flat f ≫ n := by
  calc
    _ = 𝟙 _ ⊗≫ (M'ᘁ : C) ◁ f ⊗≫ (M'ᘁ ◁ m) ▷ N ≫
          ((M'ᘁ ⊗ M') ◁ n ≫ ε_ M' M'ᘁ ▷ N') ⊗≫ 𝟙 _ := by
      simp only [flat, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (M'ᘁ : C) ◁ f ⊗≫ (M'ᘁ ◁ m) ▷ N ≫
          (ε_ M' M'ᘁ ▷ N ≫ 𝟙_ C ◁ n) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (M'ᘁ : C) ◁ f ⊗≫ (M'ᘁ ◁ m ≫ ε_ M' M'ᘁ) ▷ N ⊗≫ n := by monoidal
    _ = 𝟙 _ ⊗≫ (M'ᘁ : C) ◁ f ⊗≫ (mᘁ ▷ M ≫ ε_ M Mᘁ) ▷ N ⊗≫ n := by
      rw [rightAdjointMate_comp_evaluation]
    _ = 𝟙 _ ⊗≫ ((M'ᘁ : C) ◁ f ≫ mᘁ ▷ ((M ⊗ 𝟙_ C) ⊗ N)) ⊗≫ ε_ M Mᘁ ▷ N ⊗≫ n := by monoidal
    _ = 𝟙 _ ⊗≫ (mᘁ ▷ 𝟙_ C ≫ Mᘁ ◁ f) ⊗≫ ε_ M Mᘁ ▷ N ⊗≫ n := by rw [whisker_exchange]
    _ = _ := by simp only [flat]; monoidal

/-- The tube `[M | g ∘ (M ⊗ Z ⊗ f♭)]` associated with a context with boundary
`(𝟙, Q)` and hole `(𝟙, Z)`. -/
def PreCtx.toTube {Z Q : C} (c : PreCtx (𝟙_ C) Q (𝟙_ C) Z) : PreTube Z Q :=
  PreTube.of c.M (c.M)ᘁ ((c.M ⊗ Z) ◁ flat c.f ≫ c.g)

/-- `toTube` is invariant under the context relation. -/
theorem PreCtx.Rel.toTube_eq {Z Q : C} {c c' : PreCtx (𝟙_ C) Q (𝟙_ C) Z}
    (h : PreCtx.Rel c c') :
    (Quot.mk _ c.toTube : Tube.Hom Z Q) = Quot.mk _ c'.toTube := by
  obtain ⟨m, n, f, g⟩ := h
  rename_i M M' N N'
  refine (Quot.sound (PreTube.Rel.of_eq m (mᘁ) ?_ ((M' ⊗ Z) ◁ (flat f ≫ n) ≫ g) ?_ ?_)).symm
  · exact (coevaluation_comp_rightAdjointMate m).symm
  · calc
      _ = (M ⊗ Z) ◁ flat f ≫ ((m ▷ Z) ▷ N ≫ (M' ⊗ Z) ◁ n) ≫ g := by
        simp only [tensorHom_def, Category.assoc]
      _ = ((M ⊗ Z) ◁ flat f ≫ (m ▷ Z) ▷ N) ≫ (M' ⊗ Z) ◁ n ≫ g := by
        simp only [Category.assoc]
      _ = ((m ▷ Z) ▷ Mᘁ ≫ (M' ⊗ Z) ◁ flat f) ≫ (M' ⊗ Z) ◁ n ≫ g := by
        rw [whisker_exchange]
      _ = _ := by simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  · calc
      _ = (M' ⊗ Z) ◁ (mᘁ ≫ flat f ≫ n) ≫ g := by rw [← flat_slide]
      _ = _ := by simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- The inverse of `Γ` on hom-sets. -/
def Ctx.Hom.toTube {Z Q : C} (c : Ctx.Hom (𝟙_ C) Q (𝟙_ C) Z) : Tube.Hom Z Q :=
  Quot.lift (fun p => (Quot.mk _ p.toTube : Tube.Hom Z Q)) (fun _ _ h => h.toTube_eq) c

/-- `toTube ∘ Γ = id` on representatives. -/
theorem PreTube.toTube_toCtx {Z Q : C} (p : PreTube Z Q) :
    (Quot.mk _ p.toCtx.toTube : Tube.Hom Z Q) = Quot.mk _ p := by
  refine (Quot.sound (PreTube.Rel.of_eq (M := p.M) (D := p.D) (M' := p.M) (D' := (p.M)ᘁ)
    (𝟙 p.M) (flat (η_ p.M p.D ≫ (ρ_ p.M).inv ▷ p.D)) ?_ p.φ ?_ ?_)).symm
  · rw [coev_flat]
    monoidal
  · simp only [id_whiskerRight, Category.id_comp]
  · rfl

/-- `Γ ∘ toTube = id` on representatives. -/
theorem PreCtx.toCtx_toTube {Z Q : C} (c : PreCtx (𝟙_ C) Q (𝟙_ C) Z) :
    (Quot.mk _ c.toTube.toCtx : Ctx.Hom (𝟙_ C) Q (𝟙_ C) Z) = Quot.mk _ c := by
  refine (Quot.sound (PreCtx.Rel.of_eq (𝟙 c.M) (flat c.f)
    (η_ c.M (c.M)ᘁ ≫ (ρ_ c.M).inv ▷ (c.M)ᘁ) c.g ?_ ?_)).symm
  · calc
      c.f = (η_ c.M (c.M)ᘁ ≫ c.M ◁ flat c.f) ≫ (ρ_ c.M).inv ▷ c.N := by
        rw [coev_flat]; monoidal
      _ = _ := by simp only [tensorHom_def]; monoidal
  · simp only [PreCtx.toTube, PreTube.toCtx_of, tensorHom_def]; monoidal

end Flat

section Equivalence

variable [RightRigidCategory C]

instance : (tubeToCtx (C := C)).Faithful where
  map_injective := by
    rintro ⟨Z⟩ ⟨Q⟩ ⟨p⟩ ⟨q⟩ h
    have h' := congrArg (fun t => Ctx.Hom.toTube (Quiver.Hom.unop t)) h
    exact (PreTube.toTube_toCtx p).symm.trans (h'.trans (PreTube.toTube_toCtx q))

instance : (tubeToCtx (C := C)).Full where
  map_surjective := by
    rintro ⟨Z⟩ ⟨Q⟩ g
    have key : ∀ c : Ctx.Hom (𝟙_ C) Q (𝟙_ C) Z,
        Quot.lift (fun p => (Quot.mk _ p.toCtx : Ctx.Hom (𝟙_ C) Q (𝟙_ C) Z))
          (fun _ _ h => h.toCtx_eq) (Ctx.Hom.toTube c) = c := by
      rintro ⟨c⟩
      exact PreCtx.toCtx_toTube c
    refine ⟨Ctx.Hom.toTube g.unop, ?_⟩
    apply Quiver.Hom.unop_inj
    exact key g.unop

/-- The context `(A, B) ⟶ (𝟙, B ⊗ A*)`: bend the input wire `A` around. -/
def PreCtx.toUnit (A B : C) : PreCtx A B (𝟙_ C) (B ⊗ Aᘁ) where
  M := 𝟙_ C
  N := A
  f := (λ_ A).inv ≫ (λ_ _).inv ▷ A
  g := 𝟙 _ ⊗≫ B ◁ ε_ A Aᘁ ⊗≫ 𝟙 _

/-- The context `(𝟙, B ⊗ A*) ⟶ (A, B)`. -/
def PreCtx.fromUnit (A B : C) : PreCtx (𝟙_ C) (B ⊗ Aᘁ) A B where
  M := 𝟙_ C
  N := Aᘁ
  f := η_ A Aᘁ ≫ (λ_ A).inv ▷ Aᘁ
  g := (λ_ B).hom ▷ Aᘁ

/-- Every object `(A, B)` of the category of contexts is isomorphic to
`(𝟙, B ⊗ A*)`. -/
def Context.unitIso (A B : C) : (⟨A, B⟩ : Context C) ≅ ⟨𝟙_ C, B ⊗ Aᘁ⟩ where
  hom := Quot.mk _ (PreCtx.toUnit A B)
  inv := Quot.mk _ (PreCtx.fromUnit A B)
  hom_inv_id := by
    refine (Quot.sound (PreCtx.Rel.of_eq (λ_ (𝟙_ C)).hom (ε_ A Aᘁ)
      ((PreCtx.toUnit A B).comp (PreCtx.fromUnit A B)).f (PreCtx.id A B).g ?_ ?_)).symm
    · symm
      calc
        _ = 𝟙 _ ⊗≫ (η_ A Aᘁ ▷ A ⊗≫ A ◁ ε_ A Aᘁ) ⊗≫ 𝟙 _ := by
          simp only [PreCtx.comp, PreCtx.toUnit, PreCtx.fromUnit, tensorHom_def]; monoidal
        _ = _ := by
          rw [ExactPairing.evaluation_coevaluation'']
          simp only [PreCtx.id]; monoidal
    · simp only [PreCtx.comp, PreCtx.toUnit, PreCtx.fromUnit, PreCtx.id, tensorHom_def]
      monoidal
  inv_hom_id := by
    refine Quot.sound (PreCtx.Rel.of_eq (λ_ (𝟙_ C)).inv (η_ A Aᘁ)
      (PreCtx.id (𝟙_ C) (B ⊗ Aᘁ)).f ((PreCtx.fromUnit A B).comp (PreCtx.toUnit A B)).g ?_ ?_)
    · simp only [PreCtx.comp, PreCtx.toUnit, PreCtx.fromUnit, PreCtx.id, tensorHom_def]
      monoidal
    · symm
      calc
        _ = 𝟙 _ ⊗≫ B ◁ ((Aᘁ : C) ◁ η_ A Aᘁ ⊗≫ ε_ A Aᘁ ▷ Aᘁ) ⊗≫ 𝟙 _ := by
          simp only [PreCtx.comp, PreCtx.toUnit, PreCtx.fromUnit, tensorHom_def]; monoidal
        _ = _ := by
          rw [ExactPairing.coevaluation_evaluation'']
          simp only [PreCtx.id]; monoidal

instance : (tubeToCtx (C := C)).EssSurj where
  mem_essImage X :=
    ⟨⟨X.unop.tgt ⊗ (X.unop.src)ᘁ⟩, ⟨(Context.unitIso X.unop.src X.unop.tgt).op⟩⟩

/-- **The one-hole theorem.**  If every object of `C` has a right dual, the
functor `Γ : Tube C ⥤ (Context C)ᵒᵖ` is an equivalence of categories. -/
theorem tubeToCtx_isEquivalence : (tubeToCtx (C := C)).IsEquivalence where

/-- The equivalence `Tube(C) ≌ Ctx(C)ᵒᵖ` for a category with right duals. -/
noncomputable def tubeEquivCtxOp : Tube C ≌ (Context C)ᵒᵖ :=
  have := tubeToCtx_isEquivalence (C := C)
  (tubeToCtx (C := C)).asEquivalence

end Equivalence

end OpticsTube
