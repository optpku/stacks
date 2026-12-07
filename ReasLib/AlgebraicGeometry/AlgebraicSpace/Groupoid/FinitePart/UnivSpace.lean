module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FinitePart.ArrowPoint
/-! # The universal finite family and its morphisms
The arrow presheaf represents the universal family. Its maps lift the pointwise
operations of `ArrowPoint`; the morphisms over `B` are prepared here for assembly.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite
open TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace AlgebraicGeometry.GroupoidAlgebraicSpace
variable {S : Scheme.{u}} {B : AlgebraicSpace S}
/-- A small arrow carrier with explicit finite-family and arrow coordinates.
Only the source and membership conditions are proof fields. -/
def arrowPointModel (G : GroupoidAlgebraicSpace B) (T : Over S) : Type u :=
  { q : (FinitePart.withSectionFunctor G.s.left G.e.left (unit_source_left G)).obj (op T) ×
      G.R.left.functorOfPoints.obj (op T) //
    let p := (FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left (unit_source_left G) T) q.1
    let z : ofOver T ⟶ G.R.left := yonedaEquiv.symm q.2
    ArrowPoint.IsValid G p z }
/-- Encoding and decoding arrow points retain their two data coordinates. -/
def arrowPointModelEquiv (G : GroupoidAlgebraicSpace B) (T : Over S) : ArrowPoint G T ≃ arrowPointModel G T where
  toFun p := ⟨((FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left
      (unit_source_left G) T).symm p.toWithSection, yonedaEquiv p.z), by
    change ArrowPoint.IsValid G _ _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact ⟨p.z_source, p.factors_z⟩⟩
  invFun q := {
    toWithSection := (FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left (unit_source_left G) T) q.val.1
    z := yonedaEquiv.symm q.val.2
    z_source := q.property.1
    factors_z := q.property.2 }
  left_inv p := ArrowPoint.ext_data G (congrArg FinitePart.WithSection.Point.toPoint (Equiv.apply_symm_apply _ _))
    (Equiv.symm_apply_apply _ _)
  right_inv q := Subtype.ext (Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.apply_symm_apply _ _))
variable (G : GroupoidAlgebraicSpace B)
/-- The functor of `T`-points of the universal finite subspace `Z_univ`. -/
def arrowFunctor : (Over S)ᵒᵖ ⥤ Type u where
  obj T := arrowPointModel G T.unop
  map {T T'} h := TypeCat.ofHom fun p ↦ arrowPointModelEquiv G T'.unop
        (ArrowPoint.restrict G ((arrowPointModelEquiv G T.unop).symm p) h.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro p
    change arrowPointModelEquiv G T.unop (((arrowPointModelEquiv G T.unop).symm p).restrict G (𝟙 T.unop)) = p
    rw [ArrowPoint.restrict_id, Equiv.apply_symm_apply]
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro p
    change arrowPointModelEquiv G _ (((arrowPointModelEquiv G _).symm p).restrict G (k.unop ≫ h.unop)) =
      arrowPointModelEquiv G _ (((arrowPointModelEquiv G _).symm (arrowPointModelEquiv G _
          (((arrowPointModelEquiv G _).symm p).restrict G h.unop))).restrict G k.unop)
    rw [Equiv.symm_apply_apply, ArrowPoint.restrict_comp]
/-- Values of the arrow functor are equivalent to arrow points. -/
def arrowFunctor_obj_equiv (T : Over S) : (arrowFunctor G).obj (op T) ≃ ArrowPoint G T :=
  (arrowPointModelEquiv G T).symm
variable [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
variable [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left]
private theorem univSpace_isSheaf (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
    [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left] :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (arrowFunctor G) := sorry
private theorem univSpace_representableDiagonal (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
    [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left] :
    yoneda.relativelyRepresentable (Limits.diag (arrowFunctor G)) := sorry
private theorem univSpace_atlas (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.Separated G.s.left] [AlgebraicSpace.LocallyOfFiniteType G.s.left]
    [AlgebraicSpace.Separated G.t.left] [AlgebraicSpace.LocallyOfFiniteType G.t.left] :
    ∃ (U : Over S) (p : yoneda.obj U ⟶ arrowFunctor G),
      MorphismProperty.presheaf (MorphismProperty.over (@AlgebraicGeometry.Etale)) p ∧
        Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p := sorry
/-- The algebraic space underlying `Z_univ`. -/
def univSpace : AlgebraicSpace S := ofFunctor (arrowFunctor G) (by exact univSpace_isSheaf G)
    (by exact univSpace_representableDiagonal G) (by exact univSpace_atlas G)
/-- The functor of points of `univSpace G` is the arrow functor. -/
theorem univSpace_functorOfPoints : (univSpace G).functorOfPoints = arrowFunctor G := by
  exact ofFunctor_functorOfPoints _ _ _ _
local notation "Ufin" => FinitePart.withSectionSpace G.s.left G.e.left (unit_source_left G)
local notation "ObjectPoint" => FinitePart.WithSection.Point G.s.left G.e.left (unit_source_left G)
local notation "objectEquiv" => FinitePart.withSectionFunctor_obj_equiv G.s.left G.e.left (unit_source_left G)
local notation "arrowEquiv" => arrowPointModelEquiv G
/-- The morphism `g : U' ⟶ U` from the finite-part-with-section space of `G.s`. -/
def finitePartToU : Ufin ⟶ G.U.left := FinitePart.withSectionToY G.s.left G.e.left (unit_source_left G)
/-- Recover a with-section pair from a morphism into the with-section space. -/
def withSectionOfHom {T : Over S} (f : ofOver T ⟶ Ufin) :
    ObjectPoint T := (objectEquiv T) (yonedaEquiv (f : yoneda.obj T ⟶ (Ufin).functorOfPoints))
/-- The classifying morphism of a with-section pair. -/
@[no_expose] def withSectionHom {T : Over S} (p : ObjectPoint T) :
    ofOver T ⟶ Ufin := yonedaEquiv.symm ((objectEquiv T).symm p)
/-- The classifying morphism of a with-section pair recovers the object map `a`. -/
theorem withSectionHom_toU {T : Over S} (p : ObjectPoint T) : withSectionHom G p ≫ finitePartToU G = p.a := by
  apply yonedaEquiv.injective
  erw [yonedaEquiv_comp, withSectionHom, Equiv.apply_symm_apply]
  unfold finitePartToU
  rw [FinitePart.withSectionToY_app, Equiv.apply_symm_apply]
  rfl
/-- Recover an arrow point from a morphism into `univSpace G`. -/
def arrowPointOfHom {T : Over S} (f : ofOver T ⟶ univSpace G) : ArrowPoint G T := (arrowEquiv T).symm
    (yonedaEquiv (f : yoneda.obj T ⟶ (univSpace G).functorOfPoints))
/-- The two legs of an arrow point agree over `U`, inducing a map to the fibre product. -/
private theorem univιPoint_condition {T : Over S} (p : ArrowPoint G T) :
    withSectionHom G p.toWithSection ≫ finitePartToU G = p.z ≫ G.s.left := by
  rw [withSectionHom_toU]
  exact p.z_source.symm
/-- The map `T ⟶ U' ×_U R` associated to an arrow point. -/
def univιPoint {T : Over S} (p : ArrowPoint G T) : ofOver T ⟶ pullback (finitePartToU G) G.s.left :=
  pullback.lift (withSectionHom G p.toWithSection) p.z (by exact univιPoint_condition G p)
/-- A with-section pair and an arrow over `a` induce a map to `U' ×_U R`. -/
private theorem univPoint_condition {T : Over S} (p : ObjectPoint T)
    (z : ofOver T ⟶ G.R.left) (hz : z ≫ G.s.left = p.a) :
    withSectionHom G p ≫ finitePartToU G = z ≫ G.s.left := by
  rw [withSectionHom_toU]
  exact hz.symm
/-- The `T`-point of `U' ×_U R` associated to a with-section pair and an arrow. -/
@[no_expose] def univPoint {T : Over S} (p : ObjectPoint T) (z : ofOver T ⟶ G.R.left) (hz : z ≫ G.s.left = p.a) :
    ofOver T ⟶ pullback (finitePartToU G) G.s.left :=
  pullback.lift (withSectionHom G p) z (univPoint_condition G p z hz)
/-- The first projection of `univPoint G p z hz` is the classifying map of `p`. -/
theorem univPoint_fst {T : Over S} (p : ObjectPoint T) (z : ofOver T ⟶ G.R.left) (hz : z ≫ G.s.left = p.a) :
    univPoint G p z hz ≫ pullback.fst (finitePartToU G) G.s.left = withSectionHom G p := by
  exact pullback.lift_fst _ _ _
/-- The second projection of `univPoint G p z hz` is the arrow `z`. -/
theorem univPoint_snd {T : Over S} (p : ObjectPoint T) (z : ofOver T ⟶ G.R.left) (hz : z ≫ G.s.left = p.a) :
    univPoint G p z hz ≫ pullback.snd (finitePartToU G) G.s.left = z := by
  exact pullback.lift_snd _ _ _
private def univιApp (T : (Over S)ᵒᵖ) :
    (univSpace G).functorOfPoints.obj T ⟶ (pullback (finitePartToU G) G.s.left).functorOfPoints.obj T :=
    TypeCat.ofHom fun p ↦ yonedaEquiv (univιPoint G ((arrowEquiv T.unop).symm p) :
          yoneda.obj T.unop ⟶ (pullback (finitePartToU G) G.s.left).functorOfPoints)
private theorem univι_naturality {T T' : (Over S)ᵒᵖ} (h : T ⟶ T') :
    (univSpace G).functorOfPoints.map h ≫ univιApp G T' =
      univιApp G T ≫ (pullback (finitePartToU G) G.s.left).functorOfPoints.map h := sorry
/-- The inclusion `Z_univ ⊂ U' ×_{g, U, s} R`. -/
@[no_expose] def univι : univSpace G ⟶ pullback (finitePartToU G) G.s.left where
  app := univιApp G
  naturality {_ _} h := univι_naturality G h
/-- The graph of `z` factors through the open `p.Z ⊂ |T ×_U R|`. -/
@[no_expose] def factorsThroughOpen {T : Over S} (p : ObjectPoint T) (z : ofOver T ⟶ G.R.left) : Prop :=
  ∃ ℓ : ofOver T ⟶ (OpenSubspace.fromOpens p.Z).X,
    ℓ ≫ (OpenSubspace.fromOpens p.Z).ι ≫ pullback.fst p.a G.s.left = 𝟙 (ofOver T) ∧
      ℓ ≫ (OpenSubspace.fromOpens p.Z).ι ≫ pullback.snd p.a G.s.left = z
/-- A morphism into `U' ×_U R` factors through `Z_univ`. -/
@[no_expose] def factorsThroughUnivι {T : Over S} (q : ofOver T ⟶ pullback (finitePartToU G) G.s.left) : Prop :=
  ∃ ℓ : ofOver T ⟶ univSpace G, ℓ ≫ univι G = q
def sourceLeftApp (T : (Over S)ᵒᵖ) : (univSpace G).functorOfPoints.obj T ⟶ (Ufin).functorOfPoints.obj T :=
    TypeCat.ofHom fun p ↦ (objectEquiv T.unop).symm ((arrowEquiv T.unop).symm p).toWithSection
private theorem sourceLeft_naturality {T T' : (Over S)ᵒᵖ} (h : T ⟶ T') :
    (univSpace G).functorOfPoints.map h ≫ sourceLeftApp G T' = sourceLeftApp G T ≫ (Ufin).functorOfPoints.map h := sorry
/-- The forgetful map `Z_univ ⟶ U'` on underlying algebraic spaces. -/
def sourceLeft : univSpace G ⟶ Ufin where
  app := sourceLeftApp G
  naturality {_ _} h := by exact sourceLeft_naturality G h
def targetLeftApp (T : (Over S)ᵒᵖ) : (univSpace G).functorOfPoints.obj T ⟶ (Ufin).functorOfPoints.obj T :=
    TypeCat.ofHom fun p ↦ (objectEquiv T.unop).symm (targetPoint G ((arrowEquiv T.unop).symm p))
private theorem targetLeft_naturality {T T' : (Over S)ᵒᵖ} (h : T ⟶ T') :
    (univSpace G).functorOfPoints.map h ≫ targetLeftApp G T' = targetLeftApp G T ≫ (Ufin).functorOfPoints.map h := sorry
/-- The target map `Z_univ ⟶ U'` on underlying algebraic spaces. -/
def targetLeft : univSpace G ⟶ Ufin where
  app := targetLeftApp G
  naturality {_ _} h := by exact targetLeft_naturality G h
def unitLeftApp (T : (Over S)ᵒᵖ) : (Ufin).functorOfPoints.obj T ⟶ (univSpace G).functorOfPoints.obj T :=
    TypeCat.ofHom fun p ↦ arrowEquiv T.unop (unitPoint G ((objectEquiv T.unop) p))
private theorem unitLeft_naturality {T T' : (Over S)ᵒᵖ} (h : T ⟶ T') : (Ufin).functorOfPoints.map h ≫ unitLeftApp G T' =
      unitLeftApp G T ≫ (univSpace G).functorOfPoints.map h := sorry
/-- The identity-arrow map `U' ⟶ Z_univ` on underlying algebraic spaces. -/
def unitLeft : Ufin ⟶ univSpace G where
  app := unitLeftApp G
  naturality {_ _} h := by exact unitLeft_naturality G h
def inverseLeftApp (T : (Over S)ᵒᵖ) :
    (univSpace G).functorOfPoints.obj T ⟶ (univSpace G).functorOfPoints.obj T :=
    TypeCat.ofHom fun p ↦ arrowEquiv T.unop (inversePoint G ((arrowEquiv T.unop).symm p))
private theorem inverseLeft_naturality {T T' : (Over S)ᵒᵖ} (h : T ⟶ T') :
    (univSpace G).functorOfPoints.map h ≫ inverseLeftApp G T' =
      inverseLeftApp G T ≫ (univSpace G).functorOfPoints.map h := sorry
/-- The inverse-arrow map of `Z_univ` on underlying algebraic spaces. -/
def inverseLeft : univSpace G ⟶ univSpace G where
  app := inverseLeftApp G
  naturality {_ _} h := by exact inverseLeft_naturality G h
/-- The arrow map `Z_univ ⟶ R` sending `(u, Z, z)` to `z`. -/
def univToR : univSpace G ⟶ G.R.left := univι G ≫ pullback.snd (finitePartToU G) G.s.left
/-- The first universal projection forgets the chosen arrow. -/
theorem univι_fst : univι G ≫ pullback.fst (finitePartToU G) G.s.left = sourceLeft G := by
  apply NatTrans.ext; funext T; apply ConcreteCategory.hom_ext; intro p
  change (pullback.fst (finitePartToU G) G.s.left).app T (yonedaEquiv (univιPoint G ((arrowEquiv T.unop).symm p))) = _
  erw [← yonedaEquiv_comp]
  have hf : univιPoint G ((arrowEquiv T.unop).symm p) ≫ pullback.fst (finitePartToU G) G.s.left =
        withSectionHom G ((arrowEquiv T.unop).symm p).toWithSection :=
    pullback.lift_fst _ _ _
  exact (congrArg (fun f : ofOver T.unop ⟶ Ufin ↦ yonedaEquiv f) hf).trans (Equiv.apply_symm_apply _ _)
/-- Evaluation of the universal arrow map retains the chosen arrow. -/
theorem univToR_apply (T : (Over S)ᵒᵖ) (p : (arrowFunctor G).obj T) :
    (univToR G).app T p = yonedaEquiv (((arrowEquiv T.unop).symm p).z) := by
  change (pullback.snd (finitePartToU G) G.s.left).app T (yonedaEquiv (univιPoint G ((arrowEquiv T.unop).symm p))) = _
  erw [← yonedaEquiv_comp]
  exact congrArg (fun f : ofOver T.unop ⟶ G.R.left ↦ yonedaEquiv f) (show univιPoint G ((arrowEquiv T.unop).symm p) ≫
      pullback.snd (finitePartToU G) G.s.left = ((arrowEquiv T.unop).symm p).z from pullback.lift_snd _ _ _)
/-- The source classification recovers the source of the chosen arrow. -/
theorem sourceLeft_toU : sourceLeft G ≫ finitePartToU G = univToR G ≫ G.s.left := by
  apply NatTrans.ext; funext T; apply ConcreteCategory.hom_ext; intro p
  let q := (arrowEquiv T.unop).symm p
  have hs := congrArg (fun f : ofOver T.unop ⟶ G.U.left ↦ yonedaEquiv f) (withSectionHom_toU G q.toWithSection)
  erw [yonedaEquiv_comp, withSectionHom, Equiv.apply_symm_apply] at hs
  change (finitePartToU G).app T ((objectEquiv T.unop).symm q.toWithSection) = G.s.left.app T ((univToR G).app T p)
  rw [hs, univToR_apply]
  exact congrArg (fun f : ofOver T.unop ⟶ G.U.left ↦ yonedaEquiv f) q.z_source.symm
/-- The target classification recovers the target of the chosen arrow. -/
theorem targetLeft_toU : targetLeft G ≫ finitePartToU G = univToR G ≫ G.t.left := by
  apply NatTrans.ext; funext T; apply ConcreteCategory.hom_ext; intro p
  let q := (arrowEquiv T.unop).symm p
  have ht := congrArg (fun f : ofOver T.unop ⟶ G.U.left ↦ yonedaEquiv f) (withSectionHom_toU G (targetPoint G q))
  erw [yonedaEquiv_comp, withSectionHom, Equiv.apply_symm_apply] at ht
  change (finitePartToU G).app T ((objectEquiv T.unop).symm (targetPoint G q)) = G.t.left.app T ((univToR G).app T p)
  rw [ht, univToR_apply, targetPoint_a]
  rfl
/-- The universal arrow map sends the unit point to the original unit. -/
theorem unitLeft_toR : unitLeft G ≫ univToR G = finitePartToU G ≫ G.e.left := by
  apply NatTrans.ext; funext T; apply ConcreteCategory.hom_ext; intro p
  let q := (objectEquiv T.unop) p
  have he := congrArg (fun f : ofOver T.unop ⟶ G.U.left ↦ yonedaEquiv f) (withSectionHom_toU G q)
  erw [yonedaEquiv_comp, withSectionHom, Equiv.apply_symm_apply] at he
  change (univToR G).app T (arrowEquiv T.unop (unitPoint G q)) = G.e.left.app T ((finitePartToU G).app T p)
  rw [univToR_apply, Equiv.symm_apply_apply]
  have he' : (finitePartToU G).app T p = yonedaEquiv q.a := by
    simpa only [q, Equiv.symm_apply_apply] using he
  rw [he', unitPoint_z]
  rfl
/-- The universal arrow map sends inverse points to original inverse arrows. -/
theorem inverseLeft_toR : inverseLeft G ≫ univToR G = univToR G ≫ G.i.left := by
  apply NatTrans.ext; funext T; apply ConcreteCategory.hom_ext; intro p
  change (univToR G).app T (arrowEquiv T.unop (inversePoint G ((arrowEquiv T.unop).symm p))) =
    G.i.left.app T ((univToR G).app T p)
  rw [univToR_apply, Equiv.symm_apply_apply, univToR_apply, inversePoint_z]
  rfl
/-- Recovering a point from a morphism commutes with its arrow projection. -/
theorem arrowPointOfHom_z {T : Over S} (f : ofOver T ⟶ univSpace G) : (arrowPointOfHom G f).z = f ≫ univToR G := by
  apply yonedaEquiv.injective
  erw [yonedaEquiv_comp, univToR_apply]
  rfl
/-- Recovering a point from a morphism retains its structure map to `B`. -/
theorem arrowPointOfHom_over {T : Over S} (f : ofOver T ⟶ univSpace G) :
    (arrowPointOfHom G f).a ≫ G.U.hom = f ≫ (univToR G ≫ G.R.hom) := by
  calc _ = (arrowPointOfHom G f).z ≫ G.R.hom := (zOver_w G (arrowPointOfHom G f)).symm
    _ = _ := by rw [arrowPointOfHom_z, Category.assoc]
/-- The source projection classifies the underlying with-section pair. -/
private theorem arrowPointOfHom_source {T : Over S} (f : ofOver T ⟶ univSpace G) :
    (arrowPointOfHom G f).toWithSection = withSectionOfHom G (f ≫ sourceLeft G) := by
  unfold withSectionOfHom
  erw [yonedaEquiv_comp]
  change _ = (objectEquiv T) ((objectEquiv T).symm (arrowPointOfHom G f).toWithSection)
  exact (Equiv.apply_symm_apply _ _).symm
/-- The target projection classifies the conjugated with-section pair. -/
private theorem arrowPointOfHom_target {T : Over S} (f : ofOver T ⟶ univSpace G) :
    targetPoint G (arrowPointOfHom G f) = withSectionOfHom G (f ≫ targetLeft G) := by
  unfold withSectionOfHom
  erw [yonedaEquiv_comp]
  change _ = (objectEquiv T) ((objectEquiv T).symm (targetPoint G (arrowPointOfHom G f)))
  exact (Equiv.apply_symm_apply _ _).symm
/-- The object space `U'` of the finite-part groupoid, as an object over `B`. -/
def finitePartObject : Over B := Over.mk (finitePartToU G ≫ G.U.hom)
/-- The arrow space `Z_univ` of the finite-part groupoid, as an object over `B`. -/
def finitePartArrow : Over B := Over.mk (univToR G ≫ G.R.hom)
/-- The source map of the finite-part groupoid lies over `B`. -/
private theorem finitePart_s_w : sourceLeft G ≫ (finitePartObject G).hom = (finitePartArrow G).hom := by
  change sourceLeft G ≫ (finitePartToU G ≫ G.U.hom) = univToR G ≫ G.R.hom
  rw [← Category.assoc, sourceLeft_toU, Category.assoc, Over.w G.s]
/-- The source map `s' : Z_univ ⟶ U'`. -/
def finitePart_s : finitePartArrow G ⟶ finitePartObject G := Over.homMk (sourceLeft G) (by exact finitePart_s_w G)
/-- The target map of the finite-part groupoid lies over `B`. -/
private theorem finitePart_t_w : targetLeft G ≫ (finitePartObject G).hom = (finitePartArrow G).hom := by
  change targetLeft G ≫ (finitePartToU G ≫ G.U.hom) = univToR G ≫ G.R.hom
  rw [← Category.assoc, targetLeft_toU, Category.assoc, Over.w G.t]
/-- The target map `t' : Z_univ ⟶ U'`. -/
def finitePart_t : finitePartArrow G ⟶ finitePartObject G := Over.homMk (targetLeft G) (by exact finitePart_t_w G)
/-- The identity map of the finite-part groupoid lies over `B`. -/
private theorem finitePart_e_w : unitLeft G ≫ (finitePartArrow G).hom = (finitePartObject G).hom := by
  change unitLeft G ≫ (univToR G ≫ G.R.hom) = finitePartToU G ≫ G.U.hom
  rw [← Category.assoc, unitLeft_toR, Category.assoc, Over.w G.e]
/-- The identity-arrow map `e' : U' ⟶ Z_univ`. -/
def finitePart_e : finitePartObject G ⟶ finitePartArrow G := Over.homMk (unitLeft G) (by exact finitePart_e_w G)
/-- The inverse map of the finite-part groupoid lies over `B`. -/
private theorem finitePart_i_w : inverseLeft G ≫ (finitePartArrow G).hom = (finitePartArrow G).hom := by
  change inverseLeft G ≫ (univToR G ≫ G.R.hom) = univToR G ≫ G.R.hom
  rw [← Category.assoc, inverseLeft_toR, Category.assoc, Over.w G.i]
/-- The inverse-arrow map `i' : Z_univ ⟶ Z_univ`. -/
def finitePart_i : finitePartArrow G ⟶ finitePartArrow G := Over.homMk (inverseLeft G) (by exact finitePart_i_w G)
local notation "Cfin" => Over.left (pullback (finitePart_s G) (finitePart_t G))
local notation "pr₁" => Over.Hom.left (pullback.fst (finitePart_s G) (finitePart_t G))
local notation "pr₂" => Over.Hom.left (pullback.snd (finitePart_s G) (finitePart_t G))
/-- The later arrow point of a morphism into the composable-arrow pullback. -/
def laterPointOfHom {T : Over S} (f : ofOver T ⟶ Cfin) : ArrowPoint G T :=
  arrowPointOfHom G (f ≫ pr₁)
/-- The earlier arrow point of a morphism into the composable-arrow pullback. -/
def earlierPointOfHom {T : Over S} (f : ofOver T ⟶ Cfin) : ArrowPoint G T :=
  arrowPointOfHom G (f ≫ pr₂)
/-- Composable finite-part arrows lie over the same object of `B`. -/
private theorem laterPointOfHom_over {T : Over S} (f : ofOver T ⟶ Cfin) :
    (laterPointOfHom G f).a ≫ G.U.hom = (earlierPointOfHom G f).a ≫ G.U.hom := by
  change (arrowPointOfHom G (f ≫ pr₁)).a ≫ G.U.hom = (arrowPointOfHom G (f ≫ pr₂)).a ≫ G.U.hom
  rw [arrowPointOfHom_over, arrowPointOfHom_over, Category.assoc, Category.assoc]
  have hl := Over.w (pullback.fst (finitePart_s G) (finitePart_t G))
  have hr := Over.w (pullback.snd (finitePart_s G) (finitePart_t G))
  exact congrArg (fun k ↦ f ≫ k) (hl.trans hr.symm)
/-- The later and earlier arrows of a composable pair of finite-part arrows
are composable. -/
private theorem laterPointOfHom_comp {T : Over S} (f : ofOver T ⟶ Cfin) :
    (laterPointOfHom G f).z ≫ G.s.left = (earlierPointOfHom G f).z ≫ G.t.left := by
  change (arrowPointOfHom G (f ≫ pr₁)).z ≫ G.s.left = (arrowPointOfHom G (f ≫ pr₂)).z ≫ G.t.left
  rw [arrowPointOfHom_z, arrowPointOfHom_z]
  have hc := congrArg (fun k ↦ k.left) (pullback.condition (f := finitePart_s G) (g := finitePart_t G))
  change pr₁ ≫ sourceLeft G = pr₂ ≫ targetLeft G at hc
  have hc' := congrArg (fun k ↦ (f ≫ k) ≫ finitePartToU G) hc
  simpa only [Category.assoc, sourceLeft_toU, targetLeft_toU] using hc'
private theorem laterPointOfHom_target {T : Over S} (f : ofOver T ⟶ Cfin) :
    (laterPointOfHom G f).toWithSection = targetPoint G (earlierPointOfHom G f) := by
  change (arrowPointOfHom G (f ≫ pr₁)).toWithSection = targetPoint G (arrowPointOfHom G (f ≫ pr₂))
  rw [arrowPointOfHom_source, arrowPointOfHom_target]
  apply congrArg (withSectionOfHom G)
  have hc := congrArg (fun k ↦ k.left) (pullback.condition (f := finitePart_s G) (g := finitePart_t G))
  exact (Category.assoc _ _ _).trans ((congrArg (fun k ↦ f ≫ k) hc).trans (Category.assoc _ _ _).symm)
/-- The composite arrow point of a morphism into the composable-arrow pullback. -/
def composePointOfHom {T : Over S} (f : ofOver T ⟶ Cfin) : ArrowPoint G T :=
  composePoint G (laterPointOfHom G f) (earlierPointOfHom G f)
    (by exact laterPointOfHom_over G f) (by exact laterPointOfHom_comp G f) (by exact laterPointOfHom_target G f)
def compositionLeftApp (T : (Over S)ᵒᵖ) : (Cfin).functorOfPoints.obj T ⟶ (univSpace G).functorOfPoints.obj T :=
    TypeCat.ofHom fun φ ↦ arrowEquiv T.unop (composePointOfHom G (yonedaEquiv.symm φ : ofOver T.unop ⟶ Cfin))
private theorem compositionLeft_naturality {T T' : (Over S)ᵒᵖ} (h : T ⟶ T') :
    (Cfin).functorOfPoints.map h ≫ compositionLeftApp G T' =
      compositionLeftApp G T ≫ (univSpace G).functorOfPoints.map h := sorry
/-- The composition map of the finite-part groupoid on underlying algebraic spaces. -/
def compositionLeft : Cfin ⟶ univSpace G where
  app := compositionLeftApp G
  naturality {_ _} h := by exact compositionLeft_naturality G h
/-- Evaluation of composition retains the explicitly constructed composite point. -/
private theorem compositionLeft_yoneda {T : Over S} (f : ofOver T ⟶ Cfin) :
    yonedaEquiv (f ≫ compositionLeft G) = arrowEquiv T (composePointOfHom G f) := by
  erw [yonedaEquiv_comp]
  change arrowEquiv T (composePointOfHom G (yonedaEquiv.symm (yonedaEquiv f))) = _
  rw [Equiv.symm_apply_apply]
/-- The point recovered after composition is the pointwise composite. -/
private theorem arrowPointOfHom_composition {T : Over S} (f : ofOver T ⟶ Cfin) :
    arrowPointOfHom G (f ≫ compositionLeft G) = composePointOfHom G f := by
  unfold arrowPointOfHom
  erw [compositionLeft_yoneda, Equiv.symm_apply_apply]
/-- The composition map of the finite-part groupoid lies over `B`. -/
private theorem finitePart_c_w : compositionLeft G ≫ (finitePartArrow G).hom =
      (pullback (finitePart_s G) (finitePart_t G)).hom := by
  apply NatTrans.ext; funext T; apply ConcreteCategory.hom_ext; intro p
  let f : ofOver T.unop ⟶ Cfin := yonedaEquiv.symm p
  have hf : yonedaEquiv f = p := Equiv.apply_symm_apply _ _
  have h := arrowPointOfHom_over G (f ≫ compositionLeft G)
  rw [arrowPointOfHom_composition] at h
  have ha : (composePointOfHom G f).a ≫ G.U.hom = f ≫ (pullback (finitePart_s G) (finitePart_t G)).hom := by
    change (arrowPointOfHom G (f ≫ pr₂)).a ≫ G.U.hom = _
    rw [arrowPointOfHom_over, Category.assoc]
    exact congrArg (fun k ↦ f ≫ k) (Over.w (pullback.snd (finitePart_s G) (finitePart_t G)))
  have hm : f ≫ (compositionLeft G ≫ (finitePartArrow G).hom) = f ≫ (pullback (finitePart_s G) (finitePart_t G)).hom :=
    (Category.assoc _ _ _).symm.trans (h.symm.trans ha)
  have hm' := congrArg (fun k : ofOver T.unop ⟶ B ↦ yonedaEquiv k) hm
  erw [yonedaEquiv_comp, yonedaEquiv_comp, hf] at hm'
  exact hm'
/-- The composition map `c'` of the finite-part groupoid. -/
def finitePart_c : pullback (finitePart_s G) (finitePart_t G) ⟶ finitePartArrow G :=
  Over.homMk (compositionLeft G) (by exact finitePart_c_w G)
/-- An arrow lies in a classified finite family precisely when its classifying point
factors through the universal inclusion. -/
theorem univPoint_factors_iff {T : Over S} (p : ObjectPoint T) (z : ofOver T ⟶ G.R.left) (hz : z ≫ G.s.left = p.a) :
    factorsThroughOpen G p z ↔ factorsThroughUnivι G (univPoint G p z hz) := by
  constructor
  · intro h
    let r := ArrowPoint.of G p z hz h
    let ℓ : ofOver T ⟶ univSpace G := yonedaEquiv.symm (arrowEquiv T r)
    refine ⟨ℓ, ?_⟩
    apply yonedaEquiv.injective
    erw [yonedaEquiv_comp]
    have hℓ : yonedaEquiv ℓ = arrowEquiv T r := Equiv.apply_symm_apply _ _
    rw [hℓ]
    change yonedaEquiv (univιPoint G ((arrowEquiv T).symm (arrowEquiv T r))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rintro ⟨ℓ, hℓ⟩
    let r := arrowPointOfHom G ℓ
    have hp : r.toWithSection = p := by
      change (arrowPointOfHom G ℓ).toWithSection = p
      rw [arrowPointOfHom_source]
      have hf := congrArg (fun k ↦ k ≫ pullback.fst (finitePartToU G) G.s.left) hℓ
      rw [Category.assoc, univι_fst, univPoint_fst] at hf
      rw [hf]
      unfold withSectionOfHom withSectionHom
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hz' : r.z = z := by
      have hs := congrArg (fun k ↦ k ≫ pullback.snd (finitePartToU G) G.s.left) hℓ
      rw [Category.assoc, univPoint_snd] at hs
      exact (arrowPointOfHom_z G ℓ).trans hs
    have hf : factorsThroughOpen G r.toWithSection r.z := r.factors_z
    simpa only [hp, hz'] using hf
end AlgebraicGeometry.GroupoidAlgebraicSpace
