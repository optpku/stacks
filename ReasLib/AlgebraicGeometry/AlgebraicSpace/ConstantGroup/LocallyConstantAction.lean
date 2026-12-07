module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ConstantGroup.Points

/-!
# Locally constant sections acting on points of an algebraic space

Given `ρ : G →* Aut X`, glue `x ≫ (ρ g).hom` on the open fibres of a locally
constant function. No presentation of `X` or choice of an induced action is needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace AlgebraicGeometry.ConstantGroup.LocallyConstantAction

variable {S : Scheme.{u}}

private theorem map_comp {U V W : Over S} (f : U ⟶ V) (g : V ⟶ W) :
    AlgebraicSpace.SchemeRealization.ofOverMap (f ≫ g) =
      AlgebraicSpace.SchemeRealization.ofOverMap f ≫
        AlgebraicSpace.SchemeRealization.ofOverMap g := yoneda.map_comp f g

private theorem map_id (T : Over S) :
    AlgebraicSpace.SchemeRealization.ofOverMap (𝟙 T) = 𝟙 (ofOver T) := yoneda.map_id T

private theorem section_pull {U V : Over S} (X : AlgebraicSpace S)
    (x : ofOver V ⟶ X) (f : U ⟶ V) :
    X.functorOfPoints.map f.op (yonedaEquiv x) =
      yonedaEquiv (AlgebraicSpace.SchemeRealization.ofOverMap f ≫ x) :=
  yonedaEquiv_naturality x f

private def coverObj (T : Over S) (𝒰 : T.left.OpenCover) (i : 𝒰.I₀) : Over S :=
  Over.mk (𝒰.f i ≫ T.hom)

private def coverMap (T : Over S) (𝒰 : T.left.OpenCover) (i : 𝒰.I₀) :
    coverObj T 𝒰 i ⟶ T := Over.homMk (𝒰.f i)

private theorem cover_mem (T : Over S) (𝒰 : T.left.OpenCover) :
    Sieve.ofArrows (coverObj T 𝒰) (coverMap T 𝒰) ∈ (Scheme.fppfTopology.over S) T := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage)
    _ 𝒰.mem_grothendieckTopology

private theorem hom_ext (X : AlgebraicSpace S) (T : Over S) (𝒰 : T.left.OpenCover)
    (x y : ofOver T ⟶ X)
    (h : ∀ i, AlgebraicSpace.SchemeRealization.ofOverMap (coverMap T 𝒰 i) ≫ x = AlgebraicSpace.SchemeRealization.ofOverMap (coverMap T 𝒰 i) ≫ y) :
    x = y := by
  apply yonedaEquiv.injective
  apply ((isSheaf_iff_isSheaf_of_type _ _).mp X.isSheaf).isSheafFor
    (Presieve.ofArrows _ (coverMap T 𝒰)) (cover_mem T 𝒰) |>.isSeparatedFor.ext
  rintro W f ⟨i⟩
  exact (section_pull X x (coverMap T 𝒰 i)).trans
    ((congrArg (fun z : ofOver (coverObj T 𝒰 i) ⟶ X ↦ yonedaEquiv z) (h i)).trans
      (section_pull X y (coverMap T 𝒰 i)).symm)

private theorem hom_empty_ext (X : AlgebraicSpace S) (T : Over S) [IsEmpty T.left]
    (x y : ofOver T ⟶ X) : x = y := by
  apply yonedaEquiv.injective
  have hb : (⊥ : Sieve T) ∈ (Scheme.fppfTopology.over S) T := by
    rw [GrothendieckTopology.mem_over_iff, map_bot]
    exact Scheme.bot_mem_grothendieckTopology _
  exact (((isSheaf_iff_isSheaf_of_type _ _).mp X.isSheaf) _ hb).isSeparatedFor.ext
    (fun _ _ hf ↦ False.elim hf)

variable (G : GrpCat.{u})

/-- The fibre `a⁻¹(g)`, regarded as a scheme over the original base. -/
def fiberObj (T : Over S) (a : LocallyConstant T.left G) (g : G) : Over S :=
  Over.mk ((fiberCover G T a).f g ≫ T.hom)

/-- The inclusion of a fibre into the test scheme. -/
def fiberι (T : Over S) (a : LocallyConstant T.left G) (g : G) : fiberObj G T a g ⟶ T :=
  Over.homMk ((fiberCover G T a).f g)

/-- The locally constant function equals the fibre index on that fibre. -/
theorem fiber_value (T : Over S) (a : LocallyConstant T.left G) (g : G)
    (z : (fiberObj G T a g).left) : a ((fiberι G T a g).left z) = g := z.2

variable {G} {X : AlgebraicSpace S}

/-- The prescribed section on a single fibre. -/
def localSection (ρ : G →* Aut X) (T : Over S) (a : LocallyConstant T.left G)
    (x : ofOver T ⟶ X) (g : G) : ofOver (fiberObj G T a g) ⟶ X :=
  AlgebraicSpace.SchemeRealization.ofOverMap (fiberι G T a g) ≫ x ≫ (ρ g).hom

/-- Fibre sections agree after every pair of maps with the same composite into `T`. -/
theorem localSection_compatible (ρ : G →* Aut X) (T : Over S)
    (a : LocallyConstant T.left G) (x : ofOver T ⟶ X)
    (g h : G) (W : Over S) (p : W ⟶ fiberObj G T a g) (q : W ⟶ fiberObj G T a h)
    (hpq : p ≫ fiberι G T a g = q ≫ fiberι G T a h) :
    AlgebraicSpace.SchemeRealization.ofOverMap p ≫ localSection ρ T a x g = AlgebraicSpace.SchemeRealization.ofOverMap q ≫ localSection ρ T a x h := by
  by_cases e : g = h
  · subst h
    have epq : p = q := by
      apply Over.OverMorphism.ext
      letI : IsOpenImmersion (fiberι G T a g).left :=
        (fiberCover G T a).map_prop g
      apply (cancel_mono (fiberι G T a g).left).mp
      exact congrArg (fun f ↦ f.left) hpq
    rw [epq]
  · letI : IsEmpty W.left := ⟨fun z ↦ e <| by
      have hz := congrArg (fun f : W ⟶ T ↦ f.left z) hpq
      exact (fiber_value G T a g (p.left z)).symm.trans
        ((congrArg a hz).trans (fiber_value G T a h (q.left z)))⟩
    exact hom_empty_ext X W _ _

/-- The fibre sections form a compatible family of elements of the functor of points. -/
theorem localValues_compatible (ρ : G →* Aut X) (T : Over S)
    (a : LocallyConstant T.left G) (x : ofOver T ⟶ X) :
    Presieve.Arrows.Compatible X.functorOfPoints (fiberι G T a)
      (fun g ↦ yonedaEquiv (localSection ρ T a x g)) := by
  intro g h W p q hpq
  exact (section_pull X (localSection ρ T a x g) p).trans
    ((congrArg (fun z : ofOver W ⟶ X ↦ yonedaEquiv z)
      (localSection_compatible ρ T a x g h W p q hpq)).trans
        (section_pull X (localSection ρ T a x h) q).symm)

/-- The functor of points satisfies the sheaf condition on the fibre cover. -/
theorem fiber_isSheafFor (X : AlgebraicSpace S) (T : Over S)
    (a : LocallyConstant T.left G) :
    Presieve.IsSheafFor X.functorOfPoints (Presieve.ofArrows _ (fiberι G T a)) :=
  ((isSheaf_iff_isSheaf_of_type _ _).mp X.isSheaf).isSheafFor _
    (cover_mem T (fiberCover G T a))

/-- The action of a locally constant group section, obtained by sheaf gluing on its fibres.
The amalgamation exists by the sheaf condition of `X`; compatibility is proved above. -/
def act (ρ : G →* Aut X) (T : Over S) (a : LocallyConstant T.left G)
    (x : ofOver T ⟶ X) : ofOver T ⟶ X :=
  yonedaEquiv.symm ((fiber_isSheafFor X T a).amalgamate
    (localValues_compatible ρ T a x).familyOfElements
    (localValues_compatible ρ T a x).familyOfElements_compatible)

/-- Restriction of the glued action to `a⁻¹(g)` is postcomposition by `ρ(g)`. -/
theorem act_fiber (ρ : G →* Aut X) (T : Over S) (a : LocallyConstant T.left G)
    (x : ofOver T ⟶ X) (g : G) :
    AlgebraicSpace.SchemeRealization.ofOverMap (fiberι G T a g) ≫ act ρ T a x =
      AlgebraicSpace.SchemeRealization.ofOverMap (fiberι G T a g) ≫ x ≫ (ρ g).hom := by
  apply yonedaEquiv.injective
  let hc := localValues_compatible ρ T a x
  let hF := fiber_isSheafFor X T a
  have he : yonedaEquiv (act ρ T a x) =
      hF.amalgamate hc.familyOfElements hc.familyOfElements_compatible :=
    yonedaEquiv.apply_symm_apply _
  exact (section_pull X (act ρ T a x) (fiberι G T a g)).symm.trans
    ((congrArg (fun s : X.functorOfPoints.obj (op T) ↦
      X.functorOfPoints.map (fiberι G T a g).op s) he).trans
        ((hF.valid_glue hc.familyOfElements_compatible _ (Presieve.ofArrows.mk g)).trans
          (hc.familyOfElements_ofArrows_mk g)))

/-- The fibre restrictions uniquely determine the action section. -/
theorem act_unique (ρ : G →* Aut X) (T : Over S) (a : LocallyConstant T.left G)
    (x y : ofOver T ⟶ X)
    (hy : ∀ g, AlgebraicSpace.SchemeRealization.ofOverMap (fiberι G T a g) ≫ y =
      AlgebraicSpace.SchemeRealization.ofOverMap (fiberι G T a g) ≫ x ≫ (ρ g).hom) : y = act ρ T a x := by
  apply hom_ext X T (fiberCover G T a)
  intro g
  exact (hy g).trans (act_fiber ρ T a x g).symm

/-- The fibre formula after any test morphism on which `a` has the constant value `g`.
This also covers empty test schemes. -/
theorem act_comp_of_value (ρ : G →* Aut X) (T : Over S) (a : LocallyConstant T.left G)
    (x : ofOver T ⟶ X) (W : Over S) (f : W ⟶ T) (g : G)
    (hf : ∀ z : W.left, a (f.left z) = g) :
    AlgebraicSpace.SchemeRealization.ofOverMap f ≫ act ρ T a x =
      AlgebraicSpace.SchemeRealization.ofOverMap f ≫ x ≫ (ρ g).hom := by
  let i := fiberι G T a g
  letI : IsOpenImmersion i.left := (fiberCover G T a).map_prop g
  have hr : Set.range f.left ⊆ Set.range i.left := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨f.left z, hf z⟩, rfl⟩
  let l := IsOpenImmersion.lift i.left f.left hr
  have hl : l ≫ i.left = f.left := IsOpenImmersion.lift_fac _ _ _
  let k : W ⟶ fiberObj G T a g := Over.homMk l (by
    change l ≫ (i.left ≫ T.hom) = W.hom
    rw [← Category.assoc, hl, Over.w f])
  have hk : k ≫ i = f := by
    apply Over.OverMorphism.ext
    exact hl
  rw [← hk, map_comp]
  simpa only [i, Category.assoc] using
    congrArg (fun z ↦ AlgebraicSpace.SchemeRealization.ofOverMap k ≫ z) (act_fiber ρ T a x g)

/-- A constant group section acts by the given automorphism. -/
theorem act_const (ρ : G →* Aut X) (T : Over S) (g : G) (x : ofOver T ⟶ X) :
    act ρ T (LocallyConstant.const T.left g) x = x ≫ (ρ g).hom := by
  simpa only [map_id, Category.id_comp] using
    act_comp_of_value ρ T (LocallyConstant.const T.left g) x T (𝟙 T) g (fun _ ↦ rfl)

/-- Acting commutes with pullback along any morphism of test schemes. -/
theorem act_naturality (ρ : G →* Aut X) (T T' : Over S) (f : T' ⟶ T)
    (a : LocallyConstant T.left G) (x : ofOver T ⟶ X) :
    AlgebraicSpace.SchemeRealization.ofOverMap f ≫ act ρ T a x =
      act ρ T' (pointsMap G f a) (AlgebraicSpace.SchemeRealization.ofOverMap f ≫ x) := by
  apply hom_ext X T' (fiberCover G T' (pointsMap G f a))
  intro g
  let i := fiberι G T' (pointsMap G f a) g
  change AlgebraicSpace.SchemeRealization.ofOverMap i ≫ (AlgebraicSpace.SchemeRealization.ofOverMap f ≫ act ρ T a x) =
    AlgebraicSpace.SchemeRealization.ofOverMap i ≫ act ρ T' (pointsMap G f a) (AlgebraicSpace.SchemeRealization.ofOverMap f ≫ x)
  rw [← Category.assoc, ← map_comp,
    act_comp_of_value ρ T a x _ (i ≫ f) g (fun z ↦ fiber_value G T' _ g z),
    act_fiber]
  simp only [i, map_comp, Category.assoc]

/-- The unit locally constant section fixes every point. -/
theorem act_one (ρ : G →* Aut X) (T : Over S) (x : ofOver T ⟶ X) :
    act ρ T 1 x = x := by
  change act ρ T (LocallyConstant.const T.left 1) x = x
  rw [act_const, map_one]
  exact Category.comp_id x

/-- Multiplication of locally constant group sections agrees with successive action. -/
theorem act_mul (ρ : G →* Aut X) (T : Over S) (a b : LocallyConstant T.left G)
    (x : ofOver T ⟶ X) :
    act ρ T (a * b) x = act ρ T a (act ρ T b x) := by
  apply hom_ext X T (fiberCover G T a)
  intro g
  change G at g
  let U := fiberObj G T a g
  let i := fiberι G T a g
  apply hom_ext X U (fiberCover G U (pointsMap G i b))
  intro h
  change G at h
  let j := fiberι G U (pointsMap G i b) h
  change AlgebraicSpace.SchemeRealization.ofOverMap j ≫ (AlgebraicSpace.SchemeRealization.ofOverMap i ≫ act ρ T (a * b) x) =
    AlgebraicSpace.SchemeRealization.ofOverMap j ≫ (AlgebraicSpace.SchemeRealization.ofOverMap i ≫ act ρ T a (act ρ T b x))
  have ha (z : (fiberObj G U (pointsMap G i b) h).left) :
      a ((j ≫ i).left z) = g := fiber_value G T a g (j.left z)
  have hb (z : (fiberObj G U (pointsMap G i b) h).left) :
      b ((j ≫ i).left z) = h := fiber_value G U (pointsMap G i b) h z
  have hab (z : (fiberObj G U (pointsMap G i b) h).left) :
      (a * b) ((j ≫ i).left z) = g * h := by
    change a ((j ≫ i).left z) * b ((j ≫ i).left z) = g * h
    rw [ha, hb]
  simp only [← Category.assoc, ← map_comp]
  rw [act_comp_of_value ρ T (a * b) x _ (j ≫ i) (g * h) hab,
    act_comp_of_value ρ T a (act ρ T b x) _ (j ≫ i) g ha]
  rw [← Category.assoc (AlgebraicSpace.SchemeRealization.ofOverMap (j ≫ i))
    (act ρ T b x) (ρ g).hom, act_comp_of_value ρ T b x _ (j ≫ i) h hb, map_mul]
  simp only [Category.assoc]
  rfl

/-- The action on scheme-valued points. This depends on `ρ`, so it is not a global instance. -/
@[reducible]
def mulAction (ρ : G →* Aut X) (T : Over S) :
    MulAction (LocallyConstant T.left G) (ofOver T ⟶ X) where
  smul := act ρ T
  one_smul := act_one ρ T
  mul_smul := act_mul ρ T

/-- Action of a point of the constant group algebraic space, using `homMulEquiv`. -/
def actOfPoint {B : AlgebraicSpace S} (ρ : G →* Aut X) (T : Over S)
    (t : ofOver T ⟶ B) (a : Over.mk t ⟶ (space B G).X) (x : ofOver T ⟶ X) :
    ofOver T ⟶ X := act ρ T (homMulEquiv G T t a) x

/-- A constant point of the group algebraic space acts by its given automorphism. -/
theorem actOfPoint_const {B : AlgebraicSpace S} (ρ : G →* Aut X) (T : Over S)
    (t : ofOver T ⟶ B) (g : G) (x : ofOver T ⟶ X) :
    actOfPoint ρ T t ((homMulEquiv G T t).symm (LocallyConstant.const T.left g)) x =
      x ≫ (ρ g).hom := by
  unfold actOfPoint
  rw [MulEquiv.apply_symm_apply, act_const]

/-- The identity point of the group algebraic space fixes sections. -/
theorem actOfPoint_one {B : AlgebraicSpace S} (ρ : G →* Aut X) (T : Over S)
    (t : ofOver T ⟶ B) (x : ofOver T ⟶ X) : actOfPoint ρ T t 1 x = x := by
  unfold actOfPoint
  rw [map_one, act_one]

/-- The product of two group-algebraic-space points acts by successive action. -/
theorem actOfPoint_mul {B : AlgebraicSpace S} (ρ : G →* Aut X) (T : Over S)
    (t : ofOver T ⟶ B) (a b : Over.mk t ⟶ (space B G).X) (x : ofOver T ⟶ X) :
    actOfPoint ρ T t (a * b) x = actOfPoint ρ T t a (actOfPoint ρ T t b x) := by
  unfold actOfPoint
  rw [map_mul, act_mul]

/-- The point action is natural, using the existing comparison's naturality. -/
theorem actOfPoint_naturality {B : AlgebraicSpace S} (ρ : G →* Aut X)
    (T T' : Over S) (t : ofOver T ⟶ B) (t' : ofOver T' ⟶ B) (f : T' ⟶ T)
    (hf : AlgebraicSpace.SchemeRealization.ofOverMap f ≫ t = t')
    (a : Over.mk t ⟶ (space B G).X) (x : ofOver T ⟶ X) :
    AlgebraicSpace.SchemeRealization.ofOverMap f ≫ actOfPoint ρ T t a x =
      actOfPoint ρ T' t' (Over.homMk (V := Over.mk t) (AlgebraicSpace.SchemeRealization.ofOverMap f) hf ≫ a)
        (AlgebraicSpace.SchemeRealization.ofOverMap f ≫ x) := by
  unfold actOfPoint
  have hn := homMulEquiv_naturality G T T' t t' f hf a
  rw [hn]
  exact act_naturality ρ T T' f _ x

end AlgebraicGeometry.ConstantGroup.LocallyConstantAction
