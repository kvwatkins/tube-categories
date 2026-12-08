/-
Base case of the "two-sided optics = tube category" dictionary,
for G-graded vector spaces, for an ARBITRARY group G.

Core Lean 4 only (no Mathlib imports).

Mathematical content.  In Vec_G the simple objects are the elements of G.
* The category of monoidal contexts (the opposite of the Pastro–Street
  double) has objects (x, y) and
    Hom((x,y),(u,v)) with basis { (a,b) | a*u*b = x  and  a*v*b = y }.
* The tube category has objects g and
    Hom(g,h) with basis { t | t*g*t⁻¹ = h }.
We show that (x,y) ↦ y*x⁻¹ is a contravariant, fully faithful,
essentially surjective functor on these bases, and that one-sided
optics (no right residual b) have at most one basis element per hom.
-/

namespace OpticsTube

class Grp (G : Type) extends Mul G where
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul : ∀ a : G, one * a = a
  mul_one : ∀ a : G, a * one = a
  inv_mul : ∀ a : G, inv a * a = one
  mul_inv : ∀ a : G, a * inv a = one

namespace Grp

variable {G : Type} [Grp G]

/-! ### Basic group lemmas -/

theorem inv_mul_cancel_left (a b : G) : inv a * (a * b) = b := by
  rw [← mul_assoc, inv_mul, one_mul]

theorem mul_inv_cancel_left (a b : G) : a * (inv a * b) = b := by
  rw [← mul_assoc, mul_inv, one_mul]

theorem inv_mul_rev (a b : G) : inv (a * b) = inv b * inv a := by
  have h : (a * b) * (inv b * inv a) = one := by
    rw [mul_assoc, mul_inv_cancel_left, mul_inv]
  calc inv (a * b) = inv (a * b) * one := (mul_one _).symm
    _ = inv (a * b) * ((a * b) * (inv b * inv a)) := by rw [h]
    _ = inv b * inv a := inv_mul_cancel_left _ _

theorem inv_one : inv (one : G) = one := by
  have h := inv_mul (one : G)
  rwa [mul_one] at h

/-! ### The two categories, on basis elements -/

/-- The object map of the functor: `(x, y) ↦ y * x⁻¹`. -/
def cls (x y : G) : G := y * inv x

/-- Basis of `Hom((x,y),(u,v))` in the two-sided double of `Vec_G`. -/
@[ext] structure DHom (x y u v : G) where
  a : G
  b : G
  hx : a * u * b = x
  hy : a * v * b = y

/-- Basis of `Hom(g,h)` in the tube category of `Vec_G`. -/
structure THom (g h : G) where
  t : G
  ht : t * g * inv t = h

/-- Composition in the double: residuals multiply, outside-in. -/
def DHom.comp {x y u v r s : G} : DHom x y u v → DHom u v r s → DHom x y r s
  | ⟨a, b, hx, hy⟩, ⟨a', b', hu, hv⟩ =>
    ⟨a * a', b' * b,
      by subst hu; subst hx; simp only [mul_assoc],
      by subst hv; subst hy; simp only [mul_assoc]⟩

/-- Composition in the tube category. -/
def THom.comp {g h k : G} : THom g h → THom k g → THom k h
  | ⟨t, ht⟩, ⟨t', ht'⟩ =>
    ⟨t * t', by subst ht'; subst ht; simp only [mul_assoc, inv_mul_rev]⟩

/-! ### The functor and its inverse on hom-sets -/

/-- Double → tube (contravariant): keep the left residual. -/
def toTube {x y u v : G} : DHom x y u v → THom (cls u v) (cls x y)
  | ⟨a, _, hx, hy⟩ =>
    ⟨a, by
      subst hx; subst hy
      simp only [cls, mul_assoc, inv_mul_rev, mul_inv_cancel_left]⟩

/-- Tube → double: the right residual is forced. -/
def ofTube {x y u v : G} : THom (cls u v) (cls x y) → DHom x y u v
  | ⟨t, ht⟩ =>
    ⟨t, inv u * (inv t * x),
      by simp only [mul_assoc, mul_inv_cancel_left],
      by
        have ht' : t * (v * inv u) * inv t = y * inv x := ht
        calc t * v * (inv u * (inv t * x))
            = (t * (v * inv u) * inv t) * x := by simp only [mul_assoc]
          _ = (y * inv x) * x := by rw [ht']
          _ = y := by simp only [mul_assoc, inv_mul, mul_one]⟩

/-- Full: every tube morphism comes from the double. -/
theorem toTube_ofTube {x y u v : G} (s : THom (cls u v) (cls x y)) :
    toTube (ofTube s) = s := by
  cases s; rfl

/-- Faithful: a double morphism is determined by its image. -/
theorem ofTube_toTube {x y u v : G} (p : DHom x y u v) :
    ofTube (toTube p) = p := by
  obtain ⟨a, b, hx, hy⟩ := p
  apply DHom.ext
  · rfl
  · show inv u * (inv a * x) = b
    subst hx
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Functorial: composition is preserved (with the order reversed). -/
theorem toTube_comp {x y u v r s : G} (p : DHom x y u v) (q : DHom u v r s) :
    toTube (p.comp q) = (toTube p).comp (toTube q) := by
  obtain ⟨a, b, hx, hy⟩ := p
  obtain ⟨a', b', hu, hv⟩ := q
  rfl

/-- Essentially surjective: `(1, g) ↦ g`. -/
theorem cls_one (g : G) : cls one g = g := by
  simp only [cls, inv_one, mul_one]

/-! ### One-sided optics collapse -/

/-- Basis of a hom in the ONE-sided optic category of `Vec_G`. -/
structure OHom (x y u v : G) where
  a : G
  hx : a * u = x
  hy : a * v = y

/-- At most one basis element: one-sided optics see no centre. -/
theorem OHom.unique {x y u v : G} (p q : OHom x y u v) : p.a = q.a := by
  obtain ⟨a, hx, _⟩ := p
  obtain ⟨a', hx', _⟩ := q
  show a = a'
  have h : a * u = a' * u := hx.trans hx'.symm
  calc a = a * u * inv u := by simp only [mul_assoc, mul_inv, mul_one]
    _ = a' * u * inv u := by rw [h]
    _ = a' := by simp only [mul_assoc, mul_inv, mul_one]

end Grp

end OpticsTube
