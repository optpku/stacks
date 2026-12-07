module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Coimage
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.CospanPullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.SubringOver
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger
public import ReasLib.CategoryTheory.Cofibered.Pushforward

/-! # Pushforward of subring-over objects and minimality -/

@[expose] public section

open CategoryTheory IsLocalRing
open Functor

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

variable (p : F ⥤ ArtinianLocalAlgCat Λ k)

/-- A chosen strongly cocartesian lift of the coimage projection of `p.map (a.hom ≫ φ)`. -/
noncomputable def pushforwardLift [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    (a : Over y) :
    StronglyCocartesianLift p (ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ))) :=
  StronglyCocartesianLift.ofCleavage (cleavageOp p)
    (ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ)))

/-- The unique factorization `x' ⟶ x` over the coimage inclusion of `p.map (a.hom ≫ φ)`. -/
noncomputable def pushforwardArrow [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    (a : Over y) : (pushforwardLift p φ a).target ⟶ x :=
  IsStronglyCocartesian.map p
    (ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ)))
    (pushforwardLift p φ a).hom
    (ArtinianLocalAlgCat.image_fac (p.map (a.hom ≫ φ))).symm
    (a.hom ≫ φ)

/-- The comparison of coimages induced by a morphism of over-objects. -/
private theorem pushforwardSquare {x y : F} (φ : y ⟶ x) {a b : Over y} (η : a ⟶ b) :
    p.map (a.hom ≫ φ) ≫ 𝟙 (p.obj x) = p.map η.left ≫ p.map (b.hom ≫ φ) :=
  (Category.comp_id (p.map (a.hom ≫ φ))).trans
    ((p.congr_map
        ((congrArg (fun k => k ≫ φ) (Over.w η).symm).trans
          (Category.assoc η.left b.hom φ))).trans
      (p.map_comp η.left (b.hom ≫ φ)))

/-- The base morphism of a morphism of pushforward lifts, as a map of coimages. -/
noncomputable def pushforwardMapBase [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    {a b : Over y} (η : a ⟶ b) :
    ArtinianLocalAlgCat.image (p.map (a.hom ≫ φ)) ⟶
      p.obj (pushforwardLift p φ b).target :=
  ArtinianLocalAlgCat.imageMap (p.map (a.hom ≫ φ)) (p.map (b.hom ≫ φ))
      (p.map η.left) (𝟙 (p.obj x)) (by exact pushforwardSquare p φ η) ≫
    eqToHom (StronglyCocartesianLift.targetObj (pushforwardLift p φ b)).symm

/-- The identity used to apply the strongly cocartesian universal property to a morphism
of over-objects. -/
private theorem pushforwardMap_fac [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    {a b : Over y} (η : a ⟶ b) :
    p.map (η.left ≫ (pushforwardLift p φ b).hom) =
      ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ)) ≫ pushforwardMapBase p φ η := by
  have hquot :
      p.map η.left ≫ ArtinianLocalAlgCat.toImage (p.map (b.hom ≫ φ)) =
        ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ)) ≫
          ArtinianLocalAlgCat.imageMap (p.map (a.hom ≫ φ)) (p.map (b.hom ≫ φ))
            (p.map η.left) (𝟙 (p.obj x)) (pushforwardSquare p φ η) :=
    ArtinianLocalAlgCat.hom_ext
      (Ideal.quotient_map_comp_mkₐ _ (p.map η.left).hom
        (ArtinianLocalAlgCat.imageMap_le _ _ _ _ (pushforwardSquare p φ η))).symm
  rw [p.map_comp η.left (pushforwardLift p φ b).hom, IsHomLift.fac' p
    (ArtinianLocalAlgCat.toImage (p.map (b.hom ≫ φ))) (pushforwardLift p φ b).hom]
  simpa only [pushforwardMapBase, eqToHom_refl, Category.id_comp, Category.assoc] using
    congrArg (fun f => f ≫ eqToHom
      (IsHomLift.codomain_eq p (ArtinianLocalAlgCat.toImage (p.map (b.hom ≫ φ)))
        (pushforwardLift p φ b).hom).symm) hquot

/-- The morphism of pushforward targets induced by a morphism of over-objects. -/
noncomputable def pushforwardMap [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    {a b : Over y} (η : a ⟶ b) :
    (pushforwardLift p φ a).target ⟶ (pushforwardLift p φ b).target :=
  IsStronglyCocartesian.map p
    (ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ)))
    (pushforwardLift p φ a).hom
    (g := pushforwardMapBase p φ η)
    (f' := p.map (η.left ≫ (pushforwardLift p φ b).hom))
    (by exact pushforwardMap_fac p φ η)
    (η.left ≫ (pushforwardLift p φ b).hom)

/-- The chosen arrow factors the original composite. -/
private theorem pushforwardArrow_fac [IsFibered.InGroupoids p.op] {x y : F}
    (φ : y ⟶ x) (a : Over y) :
    (pushforwardLift p φ a).hom ≫ pushforwardArrow p φ a = a.hom ≫ φ :=
  IsStronglyCocartesian.fac p
    (ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ)))
    (pushforwardLift p φ a).hom
    (ArtinianLocalAlgCat.image_fac (p.map (a.hom ≫ φ))).symm (a.hom ≫ φ)

/-- The induced map factors the morphism followed by the chosen lift. -/
private theorem pushforwardMap_hom_fac [IsFibered.InGroupoids p.op] {x y : F}
    (φ : y ⟶ x) {a b : Over y} (η : a ⟶ b) :
    (pushforwardLift p φ a).hom ≫ pushforwardMap p φ η =
      η.left ≫ (pushforwardLift p φ b).hom :=
  IsStronglyCocartesian.fac p
    (ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ)))
    (pushforwardLift p φ a).hom (pushforwardMap_fac p φ η)
    (η.left ≫ (pushforwardLift p φ b).hom)

/-- The cocartesian factorization arrow lies over an injective algebra map. -/
theorem pushforwardArrow_injective [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    (a : Over y) : Function.Injective (p.map (pushforwardArrow p φ a)).hom := by
  have transport_injective {A B D : ArtinianLocalAlgCat Λ k} (h : A = B)
      (f : B ⟶ D) (hf : Function.Injective f.hom) :
      Function.Injective (eqToHom h ≫ f).hom := by
    subst B
    exact hf
  letI : p.IsHomLift (ArtinianLocalAlgCat.imageι (p.map (a.hom ≫ φ)))
      (pushforwardArrow p φ a) :=
    IsStronglyCocartesian.map_isHomLift p
      (ArtinianLocalAlgCat.toImage (p.map (a.hom ≫ φ)))
      (pushforwardLift p φ a).hom
      (ArtinianLocalAlgCat.image_fac (p.map (a.hom ≫ φ))).symm (a.hom ≫ φ)
  rw [IsHomLift.fac' p (ArtinianLocalAlgCat.imageι (p.map (a.hom ≫ φ)))
    (pushforwardArrow p φ a)]
  simpa only [eqToHom_refl, Category.comp_id] using
    transport_injective (pushforwardLift p φ a).targetObj
      (ArtinianLocalAlgCat.imageι (p.map (a.hom ≫ φ)))
      (ArtinianLocalAlgCat.imageι_injective _)

/-- Cancellation of a cocartesian arrow whose base arrow is an epimorphism. -/
private theorem cocartesian_ext_of_epi {C : Type*} [Category C] (q : F ⥤ C)
    {R S : C} {a b c : F} (f : R ⟶ S) (α : a ⟶ b)
    [q.IsStronglyCocartesian f α] [Epi f] {β γ : b ⟶ c}
    (h : α ≫ β = α ≫ γ) : β = γ := by
  subst_hom_lift q f α
  have hb : q.map β = q.map γ := by
    apply (cancel_epi (q.map α)).mp
    simpa only [← q.map_comp] using congrArg q.map h
  letI : q.IsHomLift (q.map β) γ := by rw [hb]; infer_instance
  exact IsStronglyCocartesian.ext q (q.map α) α (q.map β) h

/-- The chosen quotient lift can be cancelled on the left. -/
private theorem pushforwardLift_hom_ext [IsFibered.InGroupoids p.op]
    {x y z : F} (φ : y ⟶ x) (a : Over y)
    {β γ : (pushforwardLift p φ a).target ⟶ z}
    (h : (pushforwardLift p φ a).hom ≫ β =
      (pushforwardLift p φ a).hom ≫ γ) : β = γ := by
  let f := p.map (a.hom ≫ φ)
  letI : Epi (ArtinianLocalAlgCat.toImage f) := ⟨by
    intro Z g h hgh
    apply ArtinianLocalAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    obtain ⟨t, rfl⟩ := ArtinianLocalAlgCat.toImage_surjective f z
    exact AlgHom.congr_fun (congrArg ArtinianLocalAlgCat.Hom.hom hgh) t⟩
  exact cocartesian_ext_of_epi p (ArtinianLocalAlgCat.toImage f)
    (pushforwardLift p φ a).hom h

/-- A map between pushforward targets commutes with their arrows to the fixed target. -/
theorem pushforwardMap_over [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    {a b : Over y} (η : a ⟶ b) :
    pushforwardMap p φ η ≫ pushforwardArrow p φ b = pushforwardArrow p φ a := by
  apply pushforwardLift_hom_ext p φ a
  rw [← Category.assoc, pushforwardMap_hom_fac, Category.assoc,
    pushforwardArrow_fac, pushforwardArrow_fac]
  simpa only [Category.assoc] using congrArg (fun f => f ≫ φ) (Over.w η)

namespace SubringOver

/-- Push a subring-over object along an arrow using its coimage factorization. -/
noncomputable def pushforwardObj [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    (a : SubringOver p y) : SubringOver p x :=
  mk (pushforwardArrow p φ a.obj) (pushforwardArrow_injective p φ a.obj)

/-- Push a morphism of subring-over objects along an arrow. -/
noncomputable def pushforwardHom [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    {a b : SubringOver p y} (η : a ⟶ b) : pushforwardObj p φ a ⟶ pushforwardObj p φ b :=
  InducedCategory.homMk (Over.homMk (pushforwardMap p φ η.hom) (pushforwardMap_over p φ η.hom))

/-- Pushforward of subring-over morphisms preserves identities. -/
theorem pushforward_map_id [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    (a : SubringOver p y) : pushforwardHom p φ (𝟙 a) = 𝟙 (pushforwardObj p φ a) := by
  apply InducedCategory.hom_ext
  apply Over.OverMorphism.ext
  apply pushforwardLift_hom_ext p φ a.obj
  change (pushforwardLift p φ a.obj).hom ≫ pushforwardMap p φ (𝟙 a.obj) =
    (pushforwardLift p φ a.obj).hom ≫ 𝟙 _
  rw [pushforwardMap_hom_fac]
  simp

/-- Pushforward of subring-over morphisms preserves composition. -/
theorem pushforward_map_comp [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    {a b c : SubringOver p y} (η : a ⟶ b) (θ : b ⟶ c) :
    pushforwardHom p φ (η ≫ θ) = pushforwardHom p φ η ≫ pushforwardHom p φ θ := by
  apply InducedCategory.hom_ext
  apply Over.OverMorphism.ext
  apply pushforwardLift_hom_ext p φ a.obj
  change (pushforwardLift p φ a.obj).hom ≫ pushforwardMap p φ (η.hom ≫ θ.hom) =
    (pushforwardLift p φ a.obj).hom ≫
      (pushforwardMap p φ η.hom ≫ pushforwardMap p φ θ.hom)
  rw [pushforwardMap_hom_fac, ← Category.assoc, pushforwardMap_hom_fac,
    Category.assoc, pushforwardMap_hom_fac]
  exact Category.assoc _ _ _

/-- The functor sending a subring-over object to its pushforward along an arrow. -/
noncomputable def pushforward [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x) :
    SubringOver p y ⥤ SubringOver p x where
  obj := pushforwardObj p φ
  map := pushforwardHom p φ
  map_id := pushforward_map_id p φ
  map_comp := pushforward_map_comp p φ

/-- The domain of `pushforward p φ` applied to `a` lies over the coimage of
`p.map (arrow a ≫ φ)`. -/
theorem pushforward_obj_image [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    (a : SubringOver p y) :
    p.obj ((pushforward p φ).obj a).obj.left =
      ArtinianLocalAlgCat.image (p.map (arrow a ≫ φ)) :=
  (pushforwardLift p φ a.obj).targetObj

/-- The underlying arrow of `pushforward p φ` applied to `a` is the cocartesian
factorization of `arrow a ≫ φ`. -/
theorem pushforward_obj_arrow [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    (a : SubringOver p y) :
    arrow ((pushforward p φ).obj a) = pushforwardArrow p φ a.obj := rfl

/-- The pushforward of an object of `S_y` is an object of `S_x`. -/
theorem pushforward_obj_spec [IsFibered.InGroupoids p.op] {x y : F} (φ : y ⟶ x)
    (a : SubringOver p y) :
    Function.Injective (p.map (arrow ((pushforward p φ).obj a))).hom :=
  ((pushforward p φ).obj a).property

/-- Isomorphisms of Artinian local algebras are bijective on carriers. -/
private theorem base_iso_bijective {A B : ArtinianLocalAlgCat Λ k} (e : A ≅ B) :
    Function.Bijective e.hom.hom := by
  have hl : Function.LeftInverse e.inv.hom e.hom.hom :=
    fun z => AlgHom.congr_fun (congrArg ArtinianLocalAlgCat.Hom.hom e.hom_inv_id) z
  have hr : Function.RightInverse e.inv.hom e.hom.hom :=
    fun z => AlgHom.congr_fun (congrArg ArtinianLocalAlgCat.Hom.hom e.inv_hom_id) z
  exact ⟨hl.injective, hr.surjective⟩

/-- A bijective local algebra map has a residue-compatible inverse. -/
private theorem base_isIso_of_bijective {A B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B)
    (hf : Function.Bijective f.hom) : IsIso f := by
  let e := AlgEquiv.ofBijective f.hom hf
  have hi : IsLocalHom e.symm.toAlgHom := by
    have h := IsLocalHom.of_surjective e.symm.toAlgHom.toRingHom e.symm.surjective
    exact ⟨fun z hz => h.map_nonunit z hz⟩
  have hc : ArtinianLocalAlgCat.residueCompat e.symm.toAlgHom hi =
      ArtinianLocalAlgCat.residueIsoHom B := by
    apply AlgHom.ext
    intro z
    obtain ⟨z, rfl⟩ := residue_surjective z
    change A.residueFieldIso (residue _ (e.symm z)) = B.residueFieldIso (residue _ z)
    have h := AlgHom.congr_fun (ArtinianLocalAlgCat.Hom.residue_compat f)
      (residue _ (e.symm z))
    change B.residueFieldIso (residue _ (e (e.symm z))) =
      A.residueFieldIso (residue _ (e.symm z)) at h
    simpa only [e.apply_symm_apply] using h.symm
  let g : B ⟶ A := ArtinianLocalAlgCat.Hom.of e.symm.toAlgHom hi hc
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply ArtinianLocalAlgCat.hom_ext
    exact AlgHom.ext e.symm_apply_apply
  · apply ArtinianLocalAlgCat.hom_ext
    exact AlgHom.ext e.apply_symm_apply

/-- Pulling back an injective first leg along a surjection keeps the second projection
injective. The comparison uses the explicit algebra pullback. -/
private theorem pullback_snd_injective {P A B D : ArtinianLocalAlgCat Λ k}
    {r : P ⟶ A} {s : P ⟶ B} {f : A ⟶ D} {g : B ⟶ D}
    (h : IsPullback r s f g) (hf : Function.Injective f.hom)
    (hg : Function.Surjective g.hom) : Function.Injective s.hom := by
  let h' := ArtinianLocalAlgCat.isPullback_pullback f g (Or.inr hg)
  let e := h.isoIsPullback _ _ h'
  have hs : e.hom ≫ ArtinianLocalAlgCat.pullbackSnd f g (Or.inr hg) = s :=
    h.isoIsPullback_hom_snd _ _ h'
  have hinj : Function.Injective (ArtinianLocalAlgCat.pullbackSnd f g (Or.inr hg)).hom := by
    intro z t hzt
    apply Subtype.ext
    apply Prod.ext
    · exact hf (z.2.trans ((congrArg g.hom hzt).trans t.2.symm))
    · exact hzt
  rw [← hs]
  exact hinj.comp (base_iso_bijective e).1

/-- Cofiberedness in groupoids reflects isomorphisms of base arrows. -/
private theorem cofibered_isIso [IsFibered.InGroupoids p.op] {a b : F} (f : a ⟶ b)
    [IsIso (p.map f)] : IsIso f := by
  let l : p.op.StronglyCartesianLift (p.op.map f.op) :=
    ⟨_, f.op, inferInstance⟩
  letI : p.IsStronglyCocartesian (p.map f) f :=
    (StronglyCocartesianLift.ofOp l).property
  exact IsStronglyCocartesian.isIso_of_base_isIso p (p.map f) f

/-- An arrow into a subring-over object is injective on bases. -/
private theorem incoming_injective {x : F} {a b : SubringOver p x} (η : b ⟶ a) :
    Function.Injective (p.map η.hom.left).hom := by
  apply Function.Injective.of_comp (f := (p.map (arrow a)).hom)
  have h := congrArg p.map (Over.w η.hom)
  rw [p.map_comp] at h
  have hb := b.property
  change Function.Injective (p.map (arrow b)).hom at hb
  rw [← h] at hb
  exact hb

/-- A subring-over morphism with invertible underlying arrow is invertible. -/
private theorem incoming_isIso {x : F} {a b : SubringOver p x} (η : b ⟶ a)
    [IsIso η.hom.left] : IsIso η := by
  let e := Over.isoMk (asIso η.hom.left) (Over.w η.hom)
  exact ((isSubringOver p x).isoMk e).isIso_hom

/-- For a cofibered functor satisfying Schlessinger's condition (S1), pushforward
preserves minimal subring-over objects. -/
theorem pushforward_preserves_isMinimal (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsFibered.InGroupoids p.op] [HasSchlessingerS1 p] {x y : F} (φ : y ⟶ x)
    {a : SubringOver p y} (ha : IsMinimal a) :
    IsMinimal ((pushforward p φ).obj a) := by
  intro b η
  let l := pushforwardLift p φ a.obj
  have hl : Function.Surjective (p.map l.hom).hom := by
    have transport_surjective {A B D : ArtinianLocalAlgCat Λ k} (h : B = D)
        (f : A ⟶ B) (hf : Function.Surjective f.hom) :
        Function.Surjective (f ≫ eqToHom h).hom := by
      subst D
      exact hf
    rw [IsHomLift.fac' p (ArtinianLocalAlgCat.toImage (p.map (a.obj.hom ≫ φ))) l.hom]
    simpa only [eqToHom_refl, Category.id_comp] using
      transport_surjective l.targetObj.symm _
        (ArtinianLocalAlgCat.toImage_surjective (p.map (a.obj.hom ≫ φ)))
  obtain ⟨z, r, s, hs, hp⟩ := HasSchlessingerS1.exists_completion η.hom.left l.hom hl
  have hinj := pullback_snd_injective hp (incoming_injective p η) hl
  let c : SubringOver p y := mk (s ≫ arrow a) (by
    rw [p.map_comp]
    exact a.property.comp hinj)
  let θ : c ⟶ a := InducedCategory.homMk (Over.homMk s)
  letI := ha θ
  haveI : IsIso s := (Over.forget y).map_isIso θ.hom
  haveI : IsIso (p.map s) := p.map_isIso s
  have hsurj : Function.Surjective (p.map η.hom.left).hom := by
    intro t
    obtain ⟨u, hu⟩ := hl t
    let v := (CategoryTheory.inv (p.map s)).hom u
    refine ⟨(p.map r).hom v, ?_⟩
    have hw := AlgHom.congr_fun (congrArg ArtinianLocalAlgCat.Hom.hom hp.w) v
    have hv : (p.map s).hom v = u :=
      AlgHom.congr_fun (congrArg ArtinianLocalAlgCat.Hom.hom
        (IsIso.inv_hom_id (p.map s))) u
    exact hw.trans ((congrArg (p.map l.hom).hom hv).trans hu)
  letI := base_isIso_of_bijective (p.map η.hom.left)
    ⟨incoming_injective p η, hsurj⟩
  letI := cofibered_isIso p η.hom.left
  exact incoming_isIso p η

/-- Composing with an injective base arrow preserves minimality of subring-over objects. -/
private theorem isMinimal_comp {z y : F} (s : z ⟶ y)
    (hs : Function.Injective (p.map s).hom) (c : SubringOver p z) (hc : IsMinimal c) :
    IsMinimal (mk (arrow c ≫ s) (by
      rw [p.map_comp]
      exact hs.comp c.property)) := by
  intro d η
  have hw : η.hom.left ≫ (arrow c ≫ s) = arrow d := Over.w η.hom
  have hd : Function.Injective (p.map (η.hom.left ≫ arrow c)).hom := by
    apply Function.Injective.of_comp (f := (p.map s).hom)
    change Function.Injective (p.map (η.hom.left ≫ arrow c) ≫ p.map s).hom
    rw [← p.map_comp, Category.assoc, hw]
    exact d.property
  let d' : SubringOver p z := mk (η.hom.left ≫ arrow c) hd
  let θ : d' ⟶ c := InducedCategory.homMk (Over.homMk η.hom.left)
  letI := hc θ
  haveI : IsIso η.hom.left := (Over.forget z).map_isIso θ.hom
  exact incoming_isIso p η

/-- A factorization through a subring-over object descends along the coimage pushforward. -/
private theorem exists_pushforward_comparison [IsFibered.InGroupoids p.op]
    {x y : F} (φ : y ⟶ x) (b : SubringOver p y) (a : SubringOver p x)
    (m : b.obj.left ⟶ a.obj.left) (hm : arrow b ≫ φ = m ≫ arrow a) :
    Nonempty ((pushforward p φ).obj b ⟶ a) := by
  let f := p.map (arrow b ≫ φ)
  let g := p.map (arrow a)
  have hsq : f ≫ 𝟙 (p.obj x) = p.map m ≫ g := by
    dsimp [f, g]
    rw [Category.comp_id, hm, p.map_comp]
  let q := ArtinianLocalAlgCat.toImage g
  have hq : Function.Injective q.hom := by
    intro u v huv
    apply a.property
    have h := congrArg (ArtinianLocalAlgCat.imageι g).hom huv
    change (q ≫ ArtinianLocalAlgCat.imageι g).hom u =
      (q ≫ ArtinianLocalAlgCat.imageι g).hom v at h
    simpa only [q, ArtinianLocalAlgCat.image_fac] using h
  letI : IsIso q := base_isIso_of_bijective q
    ⟨hq, ArtinianLocalAlgCat.toImage_surjective g⟩
  let δ := ArtinianLocalAlgCat.imageMap f g (p.map m) (𝟙 (p.obj x)) hsq ≫ CategoryTheory.inv q
  have hquot : p.map m ≫ q = ArtinianLocalAlgCat.toImage f ≫
      ArtinianLocalAlgCat.imageMap f g (p.map m) (𝟙 (p.obj x)) hsq :=
    ArtinianLocalAlgCat.hom_ext
      (Ideal.quotient_map_comp_mkₐ _ (p.map m).hom
        (ArtinianLocalAlgCat.imageMap_le f g (p.map m) (𝟙 (p.obj x)) hsq)).symm
  have hδ : p.map m = ArtinianLocalAlgCat.toImage f ≫ δ := by
    dsimp [δ]
    rw [← Category.assoc, ← hquot]
    simp
  let l := pushforwardLift p φ b.obj
  let γ := IsStronglyCocartesian.map p (ArtinianLocalAlgCat.toImage f) l.hom hδ m
  have hγ : l.hom ≫ γ = m :=
    IsStronglyCocartesian.fac p (ArtinianLocalAlgCat.toImage f) l.hom hδ m
  have hover : γ ≫ arrow a = pushforwardArrow p φ b.obj := by
    apply pushforwardLift_hom_ext p φ b.obj
    rw [← Category.assoc, hγ, pushforwardArrow_fac]
    exact hm.symm
  exact ⟨InducedCategory.homMk (Over.homMk γ hover)⟩

/-- Over a surjective base map, every minimal subring-over object is isomorphic
to the pushforward of a minimal subring-over object. -/
theorem exists_isMinimal_of_surjective (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [IsFibered.InGroupoids p.op] [HasSchlessingerS1 p] {x y : F} (φ : y ⟶ x)
    (hφ : Function.Surjective (p.map φ).hom) (a : SubringOver p x) (ha : IsMinimal a) :
    ∃ b : SubringOver p y, IsMinimal b ∧ Nonempty ((pushforward p φ).obj b ≅ a) := by
  obtain ⟨z, r, s, hs, hp⟩ := HasSchlessingerS1.exists_completion (arrow a) φ hφ
  have hsinj := pullback_snd_injective hp a.property hφ
  obtain ⟨c, hc⟩ := exists_isMinimal p z
  let b : SubringOver p y := mk (arrow c ≫ s) (by
    rw [p.map_comp]
    exact hsinj.comp c.property)
  have hb : IsMinimal b := isMinimal_comp p s hsinj c hc
  have hm : arrow b ≫ φ = (arrow c ≫ r) ≫ arrow a := by
    change (arrow c ≫ s) ≫ φ = (arrow c ≫ r) ≫ arrow a
    rw [Category.assoc, ← hs.w, Category.assoc]
  obtain ⟨η⟩ := exists_pushforward_comparison p φ b a (arrow c ≫ r) hm
  letI := ha η
  exact ⟨b, hb, ⟨asIso η⟩⟩

end SubringOver

end CategoryTheory.Functor
