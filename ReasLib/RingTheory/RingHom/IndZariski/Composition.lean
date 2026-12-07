module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.IndZariski

@[expose] public section

universe u v w i j uA uB

namespace RingHom

namespace IndZariski.Raw

section

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]

/-- Composition of arbitrary-size ind-Zariski presentations, in a universe
containing both input presentation universes and all three ring universes. -/
theorem comp
    (f : A →+* B) (g : B →+* C)
    (hf : RingHom.IndZariski.Raw.{u, v, i} f)
    (hg : RingHom.IndZariski.Raw.{v, w, j} g) :
    RingHom.IndZariski.Raw.{u, w, max u v w i j} (g.comp f) := sorry

end

section

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The comparison map between two ind-Zariski algebras over a common base
has an ind-Zariski presentation in a universe containing both input
presentation universes and all three ring universes. -/
theorem of_over_common_base
    (hA : RingHom.IndZariski.Raw.{u, v, uA} (algebraMap R A))
    (hB : RingHom.IndZariski.Raw.{u, w, uB} (algebraMap R B)) :
    RingHom.IndZariski.Raw.{v, w, max u v w uA uB} (algebraMap A B) := sorry

end

end IndZariski.Raw

namespace IndZariski

section

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]

/-- A composite of ind-Zariski ring maps is ind-Zariski. -/
@[stacks 096Q "ind-Zariski composition"]
theorem comp (f : A →+* B) (g : B →+* C)
    (hf : f.IndZariski) (hg : g.IndZariski) :
    (g.comp f).IndZariski := sorry

/-- If `f` and `g.comp f` are ind-Zariski, then the comparison map `g` is
ind-Zariski. -/
theorem of_comp (f : A →+* B) (g : B →+* C)
    (hf : f.IndZariski) (hgf : (g.comp f).IndZariski) :
    g.IndZariski := sorry

end

section

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The algebra map between two ind-Zariski algebras over a common base is
ind-Zariski. -/
theorem of_over_common_base
    (hA : (algebraMap R A).IndZariski) (hB : (algebraMap R B).IndZariski) :
    (algebraMap A B).IndZariski := sorry

end

end IndZariski

end RingHom
