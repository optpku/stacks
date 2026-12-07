module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Data.Fintype.EquivFin
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.FiniteSeparable

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt

/-- A scheme morphism that is quasi-finite at a point induces a finite extension of residue
fields at that point. -/
theorem moduleFinite_residueField {X S : Scheme.{u}} {f : X ⟶ S} {x : X}
    (hfx : f.QuasiFiniteAt x) :
    Module.Finite (S.residueField (f x)) (X.residueField x) := by
  have hres : (X.residue x).hom.Finite :=
    RingHom.Finite.of_surjective _ IsLocalRing.residue_surjective
  have hκ : (f.residueFieldMap x).hom.QuasiFinite := by
    apply RingHom.QuasiFinite.of_comp (g := (S.residue (f x)).hom)
    rw [← CommRingCat.hom_comp, Scheme.residue_residueFieldMap,
      CommRingCat.hom_comp]
    exact (RingHom.QuasiFinite.of_finite hres).comp hfx
  letI : Algebra.QuasiFinite (S.residueField (f x)) (X.residueField x) := hκ
  exact Module.Finite.of_quasiFinite

/-- Transport the canonical residue algebra along a specified equality of image
points. This is an explicit local algebra, not an additional global instance. -/
noncomputable abbrev residueFieldAlgebraOver {X S : Scheme.{u}} (f : X ⟶ S)
    (s : S) (x : X) (hx : f x = s) : Algebra (S.residueField s) (X.residueField x) :=
  hx ▸ Scheme.Hom.residueFieldAlgebra f x

/-- The finite residue extension, expressed over the specified common image. -/
theorem moduleFinite_residueField_over {X S : Scheme.{u}} {f : X ⟶ S}
    {s : S} {x : X} (hx : f x = s) (hfx : f.QuasiFiniteAt x) :
    letI := residueFieldAlgebraOver f s x hx
    Module.Finite (S.residueField s) (X.residueField x) := by
  subst s
  exact moduleFinite_residueField hfx

/-- The transported residue action is the actual residue map with point transport. -/
theorem residueFieldAlgebraOver_algebraMap {X S : Scheme.{u}} (f : X ⟶ S)
    (s : S) (x : X) (hx : f x = s) :
    letI := residueFieldAlgebraOver f s x hx
    CommRingCat.ofHom (algebraMap (S.residueField s) (X.residueField x)) =
      (S.residueFieldCongr hx).inv ≫ f.residueFieldMap x := by
  subst s
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.id_comp]
  rfl

namespace TensorBranch

open CategoryTheory Limits
open scoped TensorProduct

variable {X U S : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ S)
    (s : S) (x : X) (u : U) (hx : f x = s) (hu : g u = s)

/-- The compatible pair whose fibre is to be split. -/
def triplet : Scheme.Pullback.Triplet f g := ⟨x, u, s, hx, hu⟩

/-- The tensor product in the order used by the field-theoretic branch API. -/
noncomputable abbrev Ring :=
  letI := residueFieldAlgebraOver f s x hx
  letI := residueFieldAlgebraOver g s u hu
  U.residueField u ⊗[S.residueField s] X.residueField x

/-- Identify the actual tensor product with the categorical residue pushout.
Both maps of this isomorphism come from the proved tensor-product pushout. -/
noncomputable def tensorIso : CommRingCat.of (Ring f g s x u hx hu) ≅
    (triplet f g s x u hx hu).tensor := by
  letI := residueFieldAlgebraOver f s x hx
  letI := residueFieldAlgebraOver g s u hu
  let e := (CommRingCat.isPushout_tensorProduct (S.residueField s)
    (U.residueField u) (X.residueField x)).flip.isoPushout
  exact e ≪≫ pushout.congrHom
    (residueFieldAlgebraOver_algebraMap f s x hx)
    (residueFieldAlgebraOver_algebraMap g s u hu)

/-- The specified inclusion of the neighbourhood residue field into the tensor. -/
noncomputable def baseInclusion : U.residueField u →+* Ring f g s x u hx hu := by
  letI := residueFieldAlgebraOver f s x hx
  letI := residueFieldAlgebraOver g s u hu
  exact Algebra.TensorProduct.includeLeftRingHom

set_option backward.isDefEq.respectTransparency false in
/-- The base inclusion agrees with the specified tensor-product inclusion. -/
theorem tensorIso_base :
    (triplet f g s x u hx hu).tensorInr ≫ (tensorIso f g s x u hx hu).inv =
      CommRingCat.ofHom (baseInclusion f g s x u hx hu) := by
  letI := residueFieldAlgebraOver f s x hx
  letI := residueFieldAlgebraOver g s u hu
  let e := (CommRingCat.isPushout_tensorProduct (S.residueField s)
    (U.residueField u) (X.residueField x)).flip
  change (pushout.inr _ _ ≫
      (pushout.congrHom (residueFieldAlgebraOver_algebraMap f s x hx)
        (residueFieldAlgebraOver_algebraMap g s u hu)).inv) ≫ e.isoPushout.inv = _
  rw [pushout.congrHom_inv]
  simp only [pushout.map, pushout.inr_desc, Category.id_comp]
  exact e.inr_isoPushout_inv

/-- The canonical morphism from the residue tensor spectrum to the scheme pullback. -/
noncomputable def toPullback : Spec (CommRingCat.of (Ring f g s x u hx hu)) ⟶
    pullback f g :=
  Spec.map (tensorIso f g s x u hx hu).inv ≫
    (triplet f g s x u hx hu).SpecTensorTo

/-- The base projection of the canonical morphism is induced by the tensor inclusion. -/
theorem toPullback_snd :
    toPullback f g s x u hx hu ≫ pullback.snd f g =
      Spec.map (CommRingCat.ofHom (baseInclusion f g s x u hx hu)) ≫ U.fromSpecResidueField u := by
  rw [toPullback, Category.assoc, Scheme.Pullback.Triplet.specTensorTo_snd,
    ← Category.assoc, ← Spec.map_comp, tensorIso_base]
  rfl

/-- A tensor-product prime gives an actual point of the scheme pullback. -/
noncomputable def point (p : PrimeSpectrum (Ring f g s x u hx hu)) :
    (pullback f g : Scheme) :=
  (triplet f g s x u hx hu).SpecTensorTo
    (Spec.map (tensorIso f g s x u hx hu).inv p)

@[simp]
theorem point_fst (p : PrimeSpectrum (Ring f g s x u hx hu)) :
    pullback.fst f g (point f g s x u hx hu p) = x :=
  (triplet f g s x u hx hu).fst_SpecTensorTo_apply _

@[simp]
theorem point_snd (p : PrimeSpectrum (Ring f g s x u hx hu)) :
    pullback.snd f g (point f g s x u hx hu p) = u :=
  (triplet f g s x u hx hu).snd_SpecTensorTo_apply _

/-- All primes give distinct points; no choice of an existence witness is involved. -/
theorem point_injective : Function.Injective (point f g s x u hx hu) := by
  intro p q h
  have H :
      (⟨triplet f g s x u hx hu, Spec.map (tensorIso f g s x u hx hu).inv p⟩ :
        Σ T : Scheme.Pullback.Triplet f g, Spec T.tensor) =
      ⟨triplet f g s x u hx hu, Spec.map (tensorIso f g s x u hx hu).inv q⟩ :=
    (Scheme.Pullback.carrierEquiv (f := f) (g := g)).symm.injective h
  have hpq : Spec.map (tensorIso f g s x u hx hu).inv p =
      Spec.map (tensorIso f g s x u hx hu).inv q := by
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using H
  exact (Scheme.homeoOfIso
    (Scheme.Spec.mapIso (tensorIso f g s x u hx hu).symm.op)).injective hpq

/-- The points attached to primes exhaust the compatible pair-fibre. -/
theorem point_surjective (w : (pullback f g : Scheme))
    (hwx : pullback.fst f g w = x) (hwu : pullback.snd f g w = u) :
    ∃ p, point f g s x u hx hu p = w := by
  let T := triplet f g s x u hx hu
  have e : Scheme.Pullback.Triplet.ofPoint w = T :=
    Scheme.Pullback.Triplet.ext hwx hwu
  let a : Spec T.tensor :=
    Spec.map (Scheme.Pullback.Triplet.tensorCongr e).inv (Scheme.Pullback.SpecOfPoint w)
  refine ⟨Spec.map (tensorIso f g s x u hx hu).hom a, ?_⟩
  have cancel : Spec.map (tensorIso f g s x u hx hu).inv
      (Spec.map (tensorIso f g s x u hx hu).hom a) = a :=
    (Scheme.homeoOfIso
      (Scheme.Spec.mapIso (tensorIso f g s x u hx hu).symm.op)).apply_symm_apply a
  change T.SpecTensorTo (Spec.map (tensorIso f g s x u hx hu).inv
    (Spec.map (tensorIso f g s x u hx hu).hom a)) = w
  rw [cancel]
  change T.SpecTensorTo
    (Spec.map (Scheme.Pullback.Triplet.tensorCongr e).inv
      (Scheme.Pullback.SpecOfPoint w)) = w
  rw [Scheme.Pullback.Triplet.tensorCongr_inv, ← Scheme.Hom.comp_apply,
    Scheme.Pullback.tensorCongr_SpecTensorTo]
  exact Scheme.Pullback.SpecTensorTo_SpecOfPoint w

/-- The native affine criterion proves that an étale morphism is locally quasi-finite. -/
theorem etale_locallyQuasiFinite [AlgebraicGeometry.Etale g] : LocallyQuasiFinite g := by
  constructor
  intro V hV W hW e
  have hEtale := (HasRingHomProperty.iff_appLE (P := @AlgebraicGeometry.Etale)).mp
    (inferInstance : AlgebraicGeometry.Etale g) ⟨V, hV⟩ ⟨W, hW⟩ e
  letI : Algebra Γ(S, V) Γ(U, W) := (g.appLE V W e).hom.toAlgebra
  letI : Algebra.Etale Γ(S, V) Γ(U, W) := hEtale
  exact inferInstanceAs (Algebra.QuasiFinite Γ(S, V) Γ(U, W))

set_option backward.isDefEq.respectTransparency false in
/-- Étale base change preserves quasi-finiteness at the specified branch point. -/
theorem point_quasiFiniteAt [AlgebraicGeometry.Etale g]
    (p : PrimeSpectrum (Ring f g s x u hx hu)) (hfx : f.QuasiFiniteAt x) :
    (pullback.snd f g).QuasiFiniteAt (point f g s x u hx hu p) := by
  let y := point f g s x u hx hu p
  letI : LocallyQuasiFinite g := etale_locallyQuasiFinite g
  letI : LocallyQuasiFinite (pullback.fst f g) := inferInstance
  have hfy : f.QuasiFiniteAt (pullback.fst f g y) := by
    simpa only [y, point_fst] using hfx
  have H : (pullback.fst f g ≫ f).QuasiFiniteAt y := by
    change ((pullback.fst f g ≫ f).stalkMap y).hom.QuasiFinite
    rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
    exact (Scheme.Hom.quasiFiniteAt (pullback.fst f g) y).comp hfy
  rw [pullback.condition] at H
  exact Scheme.Hom.quasiFiniteAt_comp_iff.mp H

/-- The inclusion of the base field into the tensor-prime residue field. -/
noncomputable def residueBaseMap (p : PrimeSpectrum (Ring f g s x u hx hu)) :
    U.residueField u →+* p.asIdeal.ResidueField :=
  (algebraMap (Ring f g s x u hx hu) p.asIdeal.ResidueField).comp
    (baseInclusion f g s x u hx hu)

/-- The residue homomorphism into the residue field of the given tensor prime.
It is induced by `toPullback`, followed by the native affine residue isomorphism. -/
noncomputable def residueEmbedding (p : PrimeSpectrum (Ring f g s x u hx hu)) :
    (pullback f g).residueField (point f g s x u hx hu p) →+* p.asIdeal.ResidueField :=
  ((toPullback f g s x u hx hu).residueFieldMap p ≫
    (Scheme.Spec.residueFieldIso (CommRingCat.of (Ring f g s x u hx hu)) p).hom).hom

set_option backward.isDefEq.respectTransparency false in
/-- The embedding of the actual point's residue field respects the base residue map. -/
theorem residueEmbedding_base (p : PrimeSpectrum (Ring f g s x u hx hu)) :
    (residueEmbedding f g s x u hx hu p).comp
      (((U.residueFieldCongr (point_snd f g s x u hx hu p)).inv ≫
        (pullback.snd f g).residueFieldMap (point f g s x u hx hu p)).hom) =
      (algebraMap (Ring f g s x u hx hu) p.asIdeal.ResidueField).comp
        (baseInclusion f g s x u hx hu) := by
  suffices H :
      CommRingCat.ofHom ((residueEmbedding f g s x u hx hu p).comp
        (((U.residueFieldCongr (point_snd f g s x u hx hu p)).inv ≫
          (pullback.snd f g).residueFieldMap (point f g s x u hx hu p)).hom)) =
      CommRingCat.ofHom ((algebraMap (Ring f g s x u hx hu) p.asIdeal.ResidueField).comp
        (baseInclusion f g s x u hx hu)) by
    exact congrArg CommRingCat.Hom.hom H
  apply Spec.map_inj.mp
  apply (cancel_mono (U.fromSpecResidueField u)).mp
  change Spec.map ((U.residueFieldCongr (point_snd f g s x u hx hu p)).inv ≫
      (pullback.snd f g).residueFieldMap (point f g s x u hx hu p) ≫
      (toPullback f g s x u hx hu).residueFieldMap p ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of (Ring f g s x u hx hu)) p).hom) ≫
      U.fromSpecResidueField u =
    Spec.map (CommRingCat.ofHom ((algebraMap (Ring f g s x u hx hu)
      p.asIdeal.ResidueField).comp (baseInclusion f g s x u hx hu))) ≫
      U.fromSpecResidueField u
  simp only [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_inv]
  rw [Scheme.residueFieldCongr_fromSpecResidueField,
    (pullback.snd f g).SpecMap_residueFieldMap_fromSpecResidueField]
  have hm : Spec.map ((toPullback f g s x u hx hu).residueFieldMap p) ≫
      (pullback f g).fromSpecResidueField (point f g s x u hx hu p) =
      (Spec (CommRingCat.of (Ring f g s x u hx hu))).fromSpecResidueField p ≫
        toPullback f g s x u hx hu :=
    (toPullback f g s x u hx hu).SpecMap_residueFieldMap_fromSpecResidueField p
  have hma := congrArg (fun k :
      Spec ((Spec (CommRingCat.of (Ring f g s x u hx hu))).residueField p) ⟶
        pullback f g => k ≫ pullback.snd f g) hm
  simp only [Category.assoc] at hma
  rw [hma, toPullback_snd,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField
      (CommRingCat.of (Ring f g s x u hx hu)) p]
  simp only [Category.assoc]
  rw [← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp,
    ← Spec.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Finite purely inseparable tensor residue fields give the same properties
for the actual scheme point, by its canonical residue embedding. -/
theorem point_residueField_properties (p : PrimeSpectrum (Ring f g s x u hx hu))
    (hfinite : (residueBaseMap f g s x u hx hu p).Finite)
    (hpure : (residueBaseMap f g s x u hx hu p).IsPurelyInseparable) :
    let r := ((U.residueFieldCongr (point_snd f g s x u hx hu p)).inv ≫
      (pullback.snd f g).residueFieldMap (point f g s x u hx hu p)).hom
    r.Finite ∧ r.IsPurelyInseparable := by
  let r := ((U.residueFieldCongr (point_snd f g s x u hx hu p)).inv ≫
    (pullback.snd f g).residueFieldMap (point f g s x u hx hu p)).hom
  let F := p.asIdeal.ResidueField
  let L := (pullback f g).residueField (point f g s x u hx hu p)
  let b : U.residueField u →+* F := (algebraMap (Ring f g s x u hx hu) F).comp
    (baseInclusion f g s x u hx hu)
  letI : Algebra (U.residueField u) L := r.toAlgebra
  letI : Algebra (U.residueField u) F := b.toAlgebra
  letI : Module (U.residueField u) F := @Algebra.toModule _ _ _ _ b.toAlgebra
  let e : L →ₐ[U.residueField u] F :=
    { __ := residueEmbedding f g s x u hx hu p
      commutes' := fun a => DFunLike.congr_fun (residueEmbedding_base f g s x u hx hu p) a }
  letI : Module.Finite (U.residueField u) F := hfinite
  letI : IsPurelyInseparable (U.residueField u) F := hpure
  have hf : Module.Finite (U.residueField u) L :=
    FiniteDimensional.of_injective (K := U.residueField u) e.toLinearMap e.injective
  letI : Algebra L F := e.toRingHom.toAlgebra
  letI : IsScalarTower (U.residueField u) L F :=
    IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  exact ⟨hf, IsPurelyInseparable.tower_bot (U.residueField u) L F⟩

end TensorBranch

namespace FiniteResidueFamily

open scoped TensorProduct

variable {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    {ι : Type*} [Finite ι] (x : ι → X) (hx : ∀ i, f (x i) = s)

/-- The specified residue algebras, as explicit data rather than a global instance. -/
noncomputable abbrev residueAlgebras : ∀ i, Algebra (S.residueField s) (X.residueField (x i)) :=
  fun i => residueFieldAlgebraOver f s (x i) (hx i)

/-- The common extension is built from the actual residue algebras, with no
quasi-finiteness proof used to select a field. -/
noncomputable def commonGalois : IntermediateField (S.residueField s)
    (AlgebraicClosure (S.residueField s)) := by
  letI := residueAlgebras f s x hx
  exact Algebra.Etale.QuasiFinite.commonGalois (S.residueField s) (fun i => X.residueField (x i))

/-- Each maximal separable residue subextension embeds into the common field. -/
noncomputable def separableEmbedding (i : ι) :=
  letI := residueAlgebras f s x hx
  Algebra.Etale.QuasiFinite.separableEmbedding (S.residueField s)
    (fun i => X.residueField (x i)) i

/-- The common field is Galois over the residue field at the common image. -/
theorem commonGalois_isGalois : IsGalois (S.residueField s) (commonGalois f s x hx) := by
  letI := residueAlgebras f s x hx
  exact inferInstanceAs (IsGalois (S.residueField s)
    (Algebra.Etale.QuasiFinite.commonGalois (S.residueField s) (fun i => X.residueField (x i))))

/-- All branches after extending to the abstract common field. -/
noncomputable abbrev Branch (i : ι) :=
  letI := residueAlgebras f s x hx
  Algebra.Etale.QuasiFinite.Branch (S.residueField s) (fun i => X.residueField (x i))
    (L := commonGalois f s x hx) i

/-- Pointwise quasi-finiteness supplies the finite-dimensional residue extensions. -/
theorem residueFieldsFinite (hq : ∀ i, f.QuasiFiniteAt (x i)) :
    letI := residueAlgebras f s x hx
    ∀ i, FiniteDimensional (S.residueField s) (X.residueField (x i)) :=
  fun i => moduleFinite_residueField_over (hx i) (hq i)

/-- The constructed common extension is finite. -/
theorem commonGalois_finite (hq : ∀ i, f.QuasiFiniteAt (x i)) : FiniteDimensional (S.residueField s) (commonGalois f s x hx) := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact inferInstanceAs (FiniteDimensional (S.residueField s)
    (Algebra.Etale.QuasiFinite.commonGalois (S.residueField s) (fun i => X.residueField (x i))))

variable (C : S.AffineOpenCover) (ci : C.I₀)
    (ap : {q : Spec (C.X ci) // C.f ci q = s})

/-- A concrete étale neighbourhood realizing the common residue extension,
using the supplied affine point over `s`. -/
noncomputable abbrev neighborhood (hq : ∀ i, f.QuasiFiniteAt (x i)) : EtaleNeighborhood S s := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact EtaleNeighborhood.commonGaloisNeighborhood S s C ci ap (fun i => X.residueField (x i))

/-- The residue field at the constructed point is the specified common extension. -/
noncomputable def residueEquiv (hq : ∀ i, f.QuasiFiniteAt (x i)) :
    (neighborhood f s x hx C ci ap hq).toEtale.left.residueField (neighborhood f s x hx C ci ap hq).point
      ≃ₐ[S.residueField s] commonGalois f s x hx := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact EtaleNeighborhood.commonGaloisResidueEquiv S s C ci ap (fun i => X.residueField (x i))

/-- The complete branch set over each original point is finite. -/
theorem branch_finite (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) : Finite (Branch f s x hx i) := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact Algebra.Etale.QuasiFinite.branchFinite (S.residueField s)
    (fun i => X.residueField (x i)) i

/-- The residue extension along each branch is finite. -/
theorem branch_residueField_finite (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) (p : Branch f s x hx i) :
    Module.Finite (commonGalois f s x hx) p.asIdeal.ResidueField := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact Algebra.Etale.QuasiFinite.branchResidueFieldFinite
    (S.residueField s) (fun i => X.residueField (x i)) p

/-- The residue extension along each branch is purely inseparable. -/
theorem branch_residueField_isPurelyInseparable (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) (p : Branch f s x hx i) :
    IsPurelyInseparable (commonGalois f s x hx) p.asIdeal.ResidueField := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact Algebra.Etale.QuasiFinite.commonGalois_branch_isPurelyInseparable
    (S.residueField s) (fun i => X.residueField (x i)) i p

/-- The complete branch set after extension to the residue field of the actual
constructed neighbourhood. -/
noncomputable abbrev NeighborhoodBranch (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) :=
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  EtaleNeighborhood.CommonGaloisBranches.Branch S s C ci ap (fun i => X.residueField (x i)) i

/-- Finiteness of the branch set for the actual constructed neighbourhood. -/
theorem neighborhoodBranch_finite (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) : Finite (NeighborhoodBranch f s x hx C ci ap hq i) := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact EtaleNeighborhood.CommonGaloisBranches.branch_finite S s C ci ap
    (fun i => X.residueField (x i)) i

/-- Finiteness over the actual neighbourhood residue field at every branch. -/
theorem neighborhoodBranch_residueField_finite (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (p : NeighborhoodBranch f s x hx C ci ap hq i) :
    Module.Finite
      ((neighborhood f s x hx C ci ap hq).toEtale.left.residueField (neighborhood f s x hx C ci ap hq).point)
      p.asIdeal.ResidueField := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact EtaleNeighborhood.CommonGaloisBranches.branch_residueField_finite S s C ci ap
    (fun i => X.residueField (x i)) i p

/-- Pure inseparability over the actual neighbourhood residue field at every branch. -/
theorem neighborhoodBranch_residueField_isPurelyInseparable (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (p : NeighborhoodBranch f s x hx C ci ap hq i) :
    IsPurelyInseparable
      ((neighborhood f s x hx C ci ap hq).toEtale.left.residueField (neighborhood f s x hx C ci ap hq).point)
      p.asIdeal.ResidueField := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  exact EtaleNeighborhood.CommonGaloisBranches.branch_residueField_isPurelyInseparable S s C ci ap
    (fun i => X.residueField (x i)) i p

/-- The scheme point belonging to a prime of the actual neighbourhood tensor.
The prime is sent through the tensor pushout and the native `SpecTensorTo` map. -/
noncomputable def neighborhoodBranchPoint (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (p : NeighborhoodBranch f s x hx C ci ap hq i) :
    (CategoryTheory.Limits.pullback f
      (neighborhood f s x hx C ci ap hq).toEtale.hom : Scheme) :=
  TensorBranch.point f (neighborhood f s x hx C ci ap hq).toEtale.hom
    s (x i) (neighborhood f s x hx C ci ap hq).point
    (hx i) (neighborhood f s x hx C ci ap hq).map_point p

/-- Every realized branch lies above the specified original point. -/
@[simp]
theorem neighborhoodBranchPoint_fst (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (p : NeighborhoodBranch f s x hx C ci ap hq i) :
    CategoryTheory.Limits.pullback.fst f
      (neighborhood f s x hx C ci ap hq).toEtale.hom
      (neighborhoodBranchPoint f s x hx C ci ap hq i p) = x i :=
  TensorBranch.point_fst _ _ _ _ _ _ _ _

/-- Every realized branch lies over the selected neighbourhood point. -/
@[simp]
theorem neighborhoodBranchPoint_snd (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (p : NeighborhoodBranch f s x hx C ci ap hq i) :
    CategoryTheory.Limits.pullback.snd f
      (neighborhood f s x hx C ci ap hq).toEtale.hom
      (neighborhoodBranchPoint f s x hx C ci ap hq i p) =
        (neighborhood f s x hx C ci ap hq).point :=
  TensorBranch.point_snd _ _ _ _ _ _ _ _

/-- Distinct primes above distinct selected original points give distinct scheme points. -/
theorem neighborhoodBranchPoint_injective (hq : ∀ i, f.QuasiFiniteAt (x i))
    (hinj : Function.Injective x) :
    Function.Injective (fun a : Σ i, NeighborhoodBranch f s x hx C ci ap hq i =>
      neighborhoodBranchPoint f s x hx C ci ap hq a.1 a.2) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  have hij : i = j := hinj (by
    have H := congrArg (CategoryTheory.Limits.pullback.fst f
      (neighborhood f s x hx C ci ap hq).toEtale.hom) h
    simpa only [neighborhoodBranchPoint_fst] using H)
  subst j
  have hpq : p = q := TensorBranch.point_injective f
    (neighborhood f s x hx C ci ap hq).toEtale.hom s (x i)
    (neighborhood f s x hx C ci ap hq).point (hx i)
    (neighborhood f s x hx C ci ap hq).map_point h
  subst q
  rfl

/-- The realized branches include every point over the selected compatible pair. -/
theorem neighborhoodBranchPoint_exhaustive (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (w : (CategoryTheory.Limits.pullback f
      (neighborhood f s x hx C ci ap hq).toEtale.hom : Scheme))
    (hw : CategoryTheory.Limits.pullback.snd f
      (neighborhood f s x hx C ci ap hq).toEtale.hom w =
        (neighborhood f s x hx C ci ap hq).point)
    (hwx : CategoryTheory.Limits.pullback.fst f
      (neighborhood f s x hx C ci ap hq).toEtale.hom w = x i) :
    ∃ p : NeighborhoodBranch f s x hx C ci ap hq i,
      neighborhoodBranchPoint f s x hx C ci ap hq i p = w :=
  TensorBranch.point_surjective _ _ _ _ _ _ _ w hwx hw

set_option backward.isDefEq.respectTransparency false in
/-- Every actual branch has a finite purely inseparable residue extension
along the actual second projection, with its proved point transport. -/
theorem neighborhoodBranchPoint_residueField_properties
    (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (p : NeighborhoodBranch f s x hx C ci ap hq i) :
    let N := neighborhood f s x hx C ci ap hq
    let y := neighborhoodBranchPoint f s x hx C ci ap hq i p
    let r := ((N.toEtale.left.residueFieldCongr
      (neighborhoodBranchPoint_snd f s x hx C ci ap hq i p)).inv ≫
      (CategoryTheory.Limits.pullback.snd f N.toEtale.hom).residueFieldMap y).hom
    r.Finite ∧ r.IsPurelyInseparable := by
  letI := residueAlgebras f s x hx
  letI := residueFieldsFinite f s x hx hq
  let N := neighborhood f s x hx C ci ap hq
  change PrimeSpectrum (TensorBranch.Ring f N.toEtale.hom s (x i) N.point
    (hx i) N.map_point) at p
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : Algebra (S.residueField s) (N.toEtale.left.residueField N.point) :=
    EtaleNeighborhood.residueFieldAlgebra N
  letI : Algebra (N.toEtale.left.residueField N.point)
      (TensorBranch.Ring f N.toEtale.hom s (x i) N.point (hx i) N.map_point) := by
    change Algebra (N.toEtale.left.residueField N.point)
      ((N.toEtale.left.residueField N.point) ⊗[S.residueField s] X.residueField (x i))
    infer_instance
  letI : Algebra (N.toEtale.left.residueField N.point) p.asIdeal.ResidueField := inferInstance
  have hb : (algebraMap (N.toEtale.left.residueField N.point) p.asIdeal.ResidueField) =
      TensorBranch.residueBaseMap f N.toEtale.hom s (x i) N.point (hx i) N.map_point p := by
    exact IsScalarTower.algebraMap_eq (N.toEtale.left.residueField N.point)
      (TensorBranch.Ring f N.toEtale.hom s (x i) N.point (hx i) N.map_point)
      p.asIdeal.ResidueField
  have hf := neighborhoodBranch_residueField_finite f s x hx C ci ap hq i p
  have hp := neighborhoodBranch_residueField_isPurelyInseparable f s x hx C ci ap hq i p
  apply TensorBranch.point_residueField_properties f N.toEtale.hom s (x i) N.point
    (hx i) N.map_point p
  · rw [← hb]
    exact RingHom.finite_algebraMap.mpr hf
  · rw [← hb]
    exact RingHom.isPurelyInseparable_algebraMap_iff.mpr hp

set_option backward.isDefEq.respectTransparency false in
/-- The actual branches are isolated in the distinguished fibre. -/
theorem neighborhoodBranchPoint_isolated [LocallyOfFiniteType f]
    (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (p : NeighborhoodBranch f s x hx C ci ap hq i) :
    let N := neighborhood f s x hx C ci ap hq
    let y := neighborhoodBranchPoint f s x hx C ci ap hq i p
    IsOpen ({(CategoryTheory.Limits.pullback.snd f N.toEtale.hom).asFiber y} :
      Set ((CategoryTheory.Limits.pullback.snd f N.toEtale.hom).fiber
        (CategoryTheory.Limits.pullback.snd f N.toEtale.hom y))) := by
  let N := neighborhood f s x hx C ci ap hq
  letI : AlgebraicGeometry.Etale N.toEtale.hom := N.toEtale.prop
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp
    (TensorBranch.point_quasiFiniteAt f N.toEtale.hom s (x i) N.point
      (hx i) N.map_point p (hq i))

/-- A finite enumeration of all tensor primes, obtained from proved finiteness. -/
noncomputable abbrev neighborhoodBranchFintype (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) :
    Fintype (NeighborhoodBranch f s x hx C ci ap hq i) :=
  @Fintype.ofFinite _ (neighborhoodBranch_finite f s x hx C ci ap hq i)

/-- The actual number of branches above each specified original point. -/
noncomputable def neighborhoodBranchCount (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) : ℕ :=
  @Fintype.card _ (neighborhoodBranchFintype f s x hx C ci ap hq i)

/-- Index all branches, with both directions furnished by a proved finite equivalence. -/
noncomputable def neighborhoodBranchEnumeration (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) :
    Fin (neighborhoodBranchCount f s x hx C ci ap hq i) ≃
      NeighborhoodBranch f s x hx C ci ap hq i :=
  (@Fintype.equivFin _ (neighborhoodBranchFintype f s x hx C ci ap hq i)).symm

/-- The scheme points with the `Fin (m i)` indexing required by tag 02LM. -/
noncomputable def indexedNeighborhoodBranchPoint (hq : ∀ i, f.QuasiFiniteAt (x i))
    (i : ι) (j : Fin (neighborhoodBranchCount f s x hx C ci ap hq i)) :
    (CategoryTheory.Limits.pullback f
      (neighborhood f s x hx C ci ap hq).toEtale.hom : Scheme) :=
  neighborhoodBranchPoint f s x hx C ci ap hq i
    (neighborhoodBranchEnumeration f s x hx C ci ap hq i j)

set_option backward.isDefEq.respectTransparency false in
/-- The finite indexing does not identify distinct scheme branches. -/
theorem indexedNeighborhoodBranchPoint_injective (hq : ∀ i, f.QuasiFiniteAt (x i))
    (hinj : Function.Injective x) :
    Function.Injective (fun a : Σ i, Fin (neighborhoodBranchCount f s x hx C ci ap hq i) =>
      indexedNeighborhoodBranchPoint f s x hx C ci ap hq a.1 a.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have H : (⟨i, neighborhoodBranchEnumeration f s x hx C ci ap hq i j⟩ :
      Σ i, NeighborhoodBranch f s x hx C ci ap hq i) =
      ⟨i', neighborhoodBranchEnumeration f s x hx C ci ap hq i' j'⟩ :=
    (neighborhoodBranchPoint_injective f s x hx C ci ap hq hinj) h
  have hii : i = i' := congrArg Sigma.fst H
  subst i'
  have hpp : neighborhoodBranchEnumeration f s x hx C ci ap hq i j =
      neighborhoodBranchEnumeration f s x hx C ci ap hq i j' := by
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using H
  have hjj := (neighborhoodBranchEnumeration f s x hx C ci ap hq i).injective hpp
  subst j'
  rfl

/-- Every compatible scheme point occurs in the finite indexing. -/
theorem indexedNeighborhoodBranchPoint_exhaustive (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι)
    (w : (CategoryTheory.Limits.pullback f
      (neighborhood f s x hx C ci ap hq).toEtale.hom : Scheme))
    (hw : CategoryTheory.Limits.pullback.snd f
      (neighborhood f s x hx C ci ap hq).toEtale.hom w =
        (neighborhood f s x hx C ci ap hq).point)
    (hwx : CategoryTheory.Limits.pullback.fst f
      (neighborhood f s x hx C ci ap hq).toEtale.hom w = x i) :
    ∃ j, indexedNeighborhoodBranchPoint f s x hx C ci ap hq i j = w := by
  obtain ⟨p, hp⟩ := neighborhoodBranchPoint_exhaustive f s x hx C ci ap hq i w hw hwx
  refine ⟨(neighborhoodBranchEnumeration f s x hx C ci ap hq i).symm p, ?_⟩
  simpa only [indexedNeighborhoodBranchPoint, Equiv.apply_symm_apply] using hp

/-- The indexed family has exactly the canonical pair-fibre as its range;
the set of branches is independent of the finite enumeration. -/
theorem indexedNeighborhoodBranchPoint_range (hq : ∀ i, f.QuasiFiniteAt (x i)) (i : ι) :
    Set.range (indexedNeighborhoodBranchPoint f s x hx C ci ap hq i) =
      {w : (CategoryTheory.Limits.pullback f
        (neighborhood f s x hx C ci ap hq).toEtale.hom : Scheme) |
        CategoryTheory.Limits.pullback.snd f
          (neighborhood f s x hx C ci ap hq).toEtale.hom w =
            (neighborhood f s x hx C ci ap hq).point ∧
        CategoryTheory.Limits.pullback.fst f
          (neighborhood f s x hx C ci ap hq).toEtale.hom w = x i} := by
  ext w
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨neighborhoodBranchPoint_snd f s x hx C ci ap hq i _,
      neighborhoodBranchPoint_fst f s x hx C ci ap hq i _⟩
  · rintro ⟨hw, hwx⟩
    exact indexedNeighborhoodBranchPoint_exhaustive f s x hx C ci ap hq i w hw hwx

/-- The actual pullback points above the chosen original family form a finite set.
This also applies to the empty family. -/
theorem neighborhoodBranchPoints_finite (hq : ∀ i, f.QuasiFiniteAt (x i)) :
    Set.Finite {w : (CategoryTheory.Limits.pullback f
      (neighborhood f s x hx C ci ap hq).toEtale.hom : Scheme) |
      CategoryTheory.Limits.pullback.snd f
        (neighborhood f s x hx C ci ap hq).toEtale.hom w =
          (neighborhood f s x hx C ci ap hq).point ∧
      ∃ i, CategoryTheory.Limits.pullback.fst f
        (neighborhood f s x hx C ci ap hq).toEtale.hom w = x i} := by
  letI : ∀ i, Finite (NeighborhoodBranch f s x hx C ci ap hq i) :=
    neighborhoodBranch_finite f s x hx C ci ap hq
  have H := Set.finite_range (fun a : Σ i, NeighborhoodBranch f s x hx C ci ap hq i =>
    neighborhoodBranchPoint f s x hx C ci ap hq a.1 a.2)
  apply H.subset
  rintro w ⟨hw, i, hi⟩
  obtain ⟨p, hp⟩ := neighborhoodBranchPoint_exhaustive f s x hx C ci ap hq i w hw hi
  exact ⟨⟨i, p⟩, hp⟩

end FiniteResidueFamily

end AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt
