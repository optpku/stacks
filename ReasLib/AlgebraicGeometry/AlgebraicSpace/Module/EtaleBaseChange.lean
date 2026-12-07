module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction

/-! # Étale base change for module pushforward on algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

/-- The canonical restriction comparison for a cartesian square with étale vertical edges. -/
def pushforwardEtaleBaseChangeNatTrans {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h_cart : IsPullback h f' f g) [Etale g] [Etale h] :
    pushforward f ⋙ restrictFunctor g ⟶ restrictFunctor h ⋙ pushforward f' :=
  Functor.whiskerLeft (pushforward f) (restrictFunctorIsoPullback g).hom ≫
    baseChange h_cart.w ≫
    Functor.whiskerRight (restrictFunctorIsoPullback h).inv (pushforward f')

/-- The canonical comparison from restriction of a pushforward to pushforward of restriction. -/
def pushforwardEtaleBaseChangeHom {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h_cart : IsPullback h f' f g) [Etale g] [Etale h] (F : X.Modules) :
    (restrictFunctor g).obj ((pushforward f).obj F) ⟶
      (pushforward f').obj ((restrictFunctor h).obj F) :=
  (pushforwardEtaleBaseChangeNatTrans h_cart).app F

/-- The module comparison morphism is the component of the base-change natural transformation. -/
theorem pushforwardEtaleBaseChangeHom_eq {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h_cart : IsPullback h f' f g) [Etale g] [Etale h] (F : X.Modules) :
    pushforwardEtaleBaseChangeHom h_cart F =
      (pushforwardEtaleBaseChangeNatTrans h_cart).app F :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transposition commutes with the specified identification of étale restriction
with pullback. The unit compatibility fixes which identification is used. -/
theorem restrictAdjunction_homEquiv_isoPullback {A B : AlgebraicSpace S}
    (e : A ⟶ B) [Etale e] (M : B.Modules) (N : A.Modules)
    (k : (pullback e).obj M ⟶ N) :
    (restrictAdjunction e).homEquiv M N
        ((restrictFunctorIsoPullback e).hom.app M ≫ k) =
      (pullbackPushforwardAdjunction e).homEquiv M N k := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_comp, ← Category.assoc, restrictFunctorIsoPullback_spec]

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of the restriction comparison is the original base-change adjoint,
conjugated by the specified restriction/pullback comparisons. In particular, the
transport attached to commutativity of the square is retained in `baseChangeAdjoint`. -/
theorem pushforwardEtaleBaseChangeHom_adjoint {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h_cart : IsPullback h f' f g) [Etale g] [Etale h] (F : X.Modules) :
    ((pullbackPushforwardAdjunction f').homEquiv _ _).symm
        (pushforwardEtaleBaseChangeHom h_cart F) =
      (pullback f').map ((restrictFunctorIsoPullback g).hom.app
          ((pushforward f).obj F)) ≫
        baseChangeAdjoint h_cart.w F ≫ (restrictFunctorIsoPullback h).inv.app F := by
  change ((pullbackPushforwardAdjunction f').homEquiv _ _).symm
    ((restrictFunctorIsoPullback g).hom.app ((pushforward f).obj F) ≫
      (baseChange h_cart.w).app F ≫
      (pushforward f').map ((restrictFunctorIsoPullback h).inv.app F)) = _
  rw [Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_right_symm]
  exact congrArg (fun k ↦
    (pullback f').map ((restrictFunctorIsoPullback g).hom.app
      ((pushforward f).obj F)) ≫ k ≫ (restrictFunctorIsoPullback h).inv.app F)
    (baseChange_adjoint h_cart.w F)

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the map of algebraic spaces transports both sides of the
pullback/pushforward adjunction. This accounts for the `eqToHom` in a square's mate. -/
theorem pullbackPushforward_homEquiv_transport {A B : AlgebraicSpace S}
    (e₁ e₂ : A ⟶ B) (w : e₁ = e₂) (M : B.Modules) (N : A.Modules)
    (k : (pullback e₁).obj M ⟶ N) :
    (pullbackPushforwardAdjunction e₂).homEquiv M N
        (eqToHom (congrArg (fun e ↦ (pullback e).obj M) w.symm) ≫ k) =
      (pullbackPushforwardAdjunction e₁).homEquiv M N k ≫
        eqToHom (congrArg (fun e ↦ (pushforward e).obj N) w) := by
  subst e₂
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The pullback composition comparison transposes to the inverse of the specified
pushforward composition comparison. -/
theorem pullbackCompIso_homEquiv {A B C : AlgebraicSpace S}
    (e : A ⟶ B) (d : B ⟶ C) (M : C.Modules) (N : A.Modules)
    (k : (pullback (e ≫ d)).obj M ⟶ N) :
    ((pullbackPushforwardAdjunction d).comp
        (pullbackPushforwardAdjunction e)).homEquiv M N
        ((pullbackCompIso e d).hom.app M ≫ k) =
      (pullbackPushforwardAdjunction (e ≫ d)).homEquiv M N k ≫
        (pushforwardComp e d).inv.app N := by
  have hu := unit_conjugateEquiv_symm
    (pullbackPushforwardAdjunction (e ≫ d))
    ((pullbackPushforwardAdjunction d).comp (pullbackPushforwardAdjunction e))
    (pushforwardComp e d).inv M
  change (pullbackPushforwardAdjunction (e ≫ d)).unit.app M ≫
      (pushforwardComp e d).inv.app ((pullback (e ≫ d)).obj M) =
    ((pullbackPushforwardAdjunction d).comp
      (pullbackPushforwardAdjunction e)).unit.app M ≫
        (pushforward e ⋙ pushforward d).map ((pullbackCompIso e d).hom.app M) at hu
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_comp, ← Category.assoc, ← hu, Category.assoc,
    ← (pushforwardComp e d).inv.naturality k, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse pullback composition comparison transposes to the forward
pushforward composition comparison. -/
theorem pullbackCompIso_inv_homEquiv {A B C : AlgebraicSpace S}
    (e : A ⟶ B) (d : B ⟶ C) (M : C.Modules) (N : A.Modules)
    (k : (pullback e).obj ((pullback d).obj M) ⟶ N) :
    (pullbackPushforwardAdjunction (e ≫ d)).homEquiv M N
        ((pullbackCompIso e d).inv.app M ≫ k) =
      ((pullbackPushforwardAdjunction d).comp
        (pullbackPushforwardAdjunction e)).homEquiv M N k ≫
          (pushforwardComp e d).hom.app N := by
  have hc := pullbackCompIso_homEquiv e d M N
    ((pullbackCompIso e d).inv.app M ≫ k)
  simp only [Iso.hom_inv_id_app_assoc] at hc
  rw [hc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Equality transport of pullback functors has the corresponding pushforward
transport as its conjugate. -/
theorem pullbackPushforward_conjugate_transport {A B : AlgebraicSpace S}
    (e₁ e₂ : A ⟶ B) (w : e₁ = e₂) :
    conjugateEquiv (pullbackPushforwardAdjunction e₁) (pullbackPushforwardAdjunction e₂)
        (eqToHom (congrArg (fun e ↦ pullback e) w.symm)) =
      eqToHom (congrArg (fun e ↦ pushforward e) w) := by
  subst e₂
  simp


set_option backward.isDefEq.respectTransparency false in
/-- Transposing the inverse restriction comparison gives the actual restriction unit. -/
theorem restrictFunctorIsoPullback_inv_homEquiv {A B : AlgebraicSpace S}
    (e : A ⟶ B) [Etale e] (M : B.Modules) :
    (pullbackPushforwardAdjunction e).homEquiv M ((restrictFunctor e).obj M)
        ((restrictFunctorIsoPullback e).inv.app M) =
      (restrictAdjunction e).unit.app M := by
  rw [← restrictAdjunction_homEquiv_isoPullback]
  simp only [Iso.hom_inv_id_app, Adjunction.homEquiv_id]

set_option backward.isDefEq.respectTransparency false in
/-- Transposing the pulled-back counit cancels the original adjunction. -/
theorem pullbackPushforward_comp_counit_homEquiv {A B C : AlgebraicSpace S}
    (e : A ⟶ B) (d : B ⟶ C) (F : B.Modules) (N : A.Modules)
    (k : (pullback e).obj F ⟶ N) :
    ((pullbackPushforwardAdjunction d).comp
        (pullbackPushforwardAdjunction e)).homEquiv ((pushforward d).obj F) N
        ((pullback e).map ((pullbackPushforwardAdjunction d).counit.app F) ≫ k) =
      (pushforward d).map ((pullbackPushforwardAdjunction e).homEquiv F N k) := by
  rw [Adjunction.comp_homEquiv]
  change (pullbackPushforwardAdjunction d).homEquiv _ _
    ((pullbackPushforwardAdjunction e).homEquiv _ _
      ((pullback e).map ((pullbackPushforwardAdjunction d).counit.app F) ≫ k)) = _
  rw [(pullbackPushforwardAdjunction e).homEquiv_naturality_left,
    (pullbackPushforwardAdjunction d).homEquiv_naturality_right]
  dsimp only [Functor.id_obj]
  have hc : (pullbackPushforwardAdjunction d).homEquiv ((pushforward d).obj F) F
      ((pullbackPushforwardAdjunction d).counit.app F) = 𝟙 _ := by
    rw [← (pullbackPushforwardAdjunction d).homEquiv_symm_id F]
    exact ((pullbackPushforwardAdjunction d).homEquiv _ _).apply_symm_apply (𝟙 _)
  rw [hc, Category.id_comp]

private theorem etaleBaseChange_assoc_four {C : Type*} [Category* C]
    {A₀ A₁ A₂ A₃ A₄ A₅ : C} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂)
    (c : A₂ ⟶ A₃) (d : A₃ ⟶ A₄) (e : A₄ ⟶ A₅) :
    (a ≫ b ≫ c ≫ d) ≫ e = a ≫ b ≫ c ≫ (d ≫ e) := by
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The iterated transpose of the pullback comparisons around a commutative square.
The source module is arbitrary, so this calculation does not unfold a pushforward object. -/
theorem pullbackPushforward_square_homEquiv {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (w : h ≫ f = f' ≫ g) (M : Y.Modules) (N : X'.Modules)
    (q : (pullback h).obj ((pullback f).obj M) ⟶ N) :
    ((pullbackPushforwardAdjunction g).comp
        (pullbackPushforwardAdjunction f')).homEquiv M N
        ((pullbackCompIso f' g).hom.app M ≫
          eqToHom (congrArg (fun e ↦ (pullback e).obj M) w.symm) ≫
          (pullbackCompIso h f).inv.app M ≫ q) =
      ((pullbackPushforwardAdjunction f).comp
        (pullbackPushforwardAdjunction h)).homEquiv M N q ≫
        (pushforwardComp h f).hom.app N ≫
        eqToHom (congrArg (fun e ↦ (pushforward e).obj N) w) ≫
        (pushforwardComp f' g).inv.app N := by
  rw [pullbackCompIso_homEquiv f' g,
    pullbackPushforward_homEquiv_transport (h ≫ f) (f' ≫ g) w,
    pullbackCompIso_inv_homEquiv h f]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition may be incorporated in the square transpose before a source
module is specialized to a pushforward. -/
theorem pullbackPushforward_square_postcomp_homEquiv {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (w : h ≫ f = f' ≫ g) (M : Y.Modules) (T : X.Modules) (N : X'.Modules)
    (d : (pullback f).obj M ⟶ T) (k : (pullback h).obj T ⟶ N) :
    ((pullbackPushforwardAdjunction g).comp
        (pullbackPushforwardAdjunction f')).homEquiv M N
        (show (pullback f').obj ((pullback g).obj M) ⟶ N from
          ((pullbackCompIso f' g).hom.app M ≫
            eqToHom (congrArg (fun e ↦ (pullback e).obj M) w.symm) ≫
            (pullbackCompIso h f).inv.app M ≫ (pullback h).map d) ≫ k) =
      ((pullbackPushforwardAdjunction f).comp
        (pullbackPushforwardAdjunction h)).homEquiv M N
          ((pullback h).map d ≫ k) ≫
        (pushforwardComp h f).hom.app N ≫
        eqToHom (congrArg (fun e ↦ (pushforward e).obj N) w) ≫
        (pushforwardComp f' g).inv.app N := by
  rw [etaleBaseChange_assoc_four, pullbackPushforward_square_homEquiv w]

set_option backward.isDefEq.respectTransparency false in
/-- The square calculation applies to a specified morphism once its formula has
been proved, without unfolding that morphism under the adjunction. -/
theorem pullbackPushforward_square_postcomp_of_eq {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (w : h ≫ f = f' ≫ g) (M : Y.Modules) (T : X.Modules) (N : X'.Modules)
    (d : (pullback f).obj M ⟶ T) (k : (pullback h).obj T ⟶ N)
    (t : (pullback (f' ≫ g)).obj M = (pullback (h ≫ f)).obj M)
    (b : (pullback f').obj ((pullback g).obj M) ⟶ (pullback h).obj T)
    (hb : b = (pullbackCompIso f' g).hom.app M ≫
      eqToHom t ≫
      (pullbackCompIso h f).inv.app M ≫ (pullback h).map d) :
    ((pullbackPushforwardAdjunction g).comp
        (pullbackPushforwardAdjunction f')).homEquiv M N (b ≫ k) =
      ((pullbackPushforwardAdjunction f).comp
        (pullbackPushforwardAdjunction h)).homEquiv M N
          ((pullback h).map d ≫ k) ≫
        (pushforwardComp h f).hom.app N ≫
        eqToHom (congrArg (fun e ↦ (pushforward e).obj N) w) ≫
        (pushforwardComp f' g).inv.app N := by
  have ht : t = congrArg (fun e ↦ (pullback e).obj M) w.symm := Subsingleton.elim _ _
  subst ht
  subst b
  exact pullbackPushforward_square_postcomp_homEquiv w M T N d k

set_option backward.isDefEq.respectTransparency false in
/-- The specified base-change adjoint, with its original source and target retained. -/
theorem baseChangeAdjoint_formula {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (w : h ≫ f = f' ≫ g) (F : X.Modules) :
    baseChangeAdjoint w F =
      (pullbackCompIso f' g).hom.app ((pushforward f).obj F) ≫
        eqToHom (baseChangeAdjoint._proof_1 w F) ≫
        (pullbackCompIso h f).inv.app ((pushforward f).obj F) ≫
        (pullback h).map ((pullbackPushforwardAdjunction f).counit.app F) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The iterated transpose of the counit composite defining base change. Its target
is the successive pushforward of `N`; both composition comparisons and the square's
transport are explicit. -/
theorem baseChangeAdjoint_comp_homEquiv {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (w : h ≫ f = f' ≫ g) (F : X.Modules) (N : X'.Modules)
    (k : (pullback h).obj F ⟶ N) :
    ((pullbackPushforwardAdjunction g).comp
        (pullbackPushforwardAdjunction f')).homEquiv ((pushforward f).obj F) N
        (baseChangeAdjoint w F ≫ k) =
      (pushforward f).map ((pullbackPushforwardAdjunction h).homEquiv F N k) ≫
        (pushforwardComp h f).hom.app N ≫
        eqToHom (congrArg (fun e ↦ (pushforward e).obj N) w) ≫
        (pushforwardComp f' g).inv.app N := by
  have hs := pullbackPushforward_square_postcomp_of_eq w ((pushforward f).obj F) F N
    ((pullbackPushforwardAdjunction f).counit.app F) k
      (baseChangeAdjoint._proof_1 w F) (baseChangeAdjoint w F)
      (baseChangeAdjoint_formula w F)
  have hc := pullbackPushforward_comp_counit_homEquiv h f F N k
  have hr := congrArg (fun (z : (pushforward f).obj F ⟶
      (pushforward f).obj ((pushforward h).obj N)) ↦
        z ≫ (pushforwardComp h f).hom.app N ≫
          eqToHom (congrArg (fun e ↦ (pushforward e).obj N) w) ≫
          (pushforwardComp f' g).inv.app N) hc
  have hout := hs.trans hr
  exact hout

set_option backward.isDefEq.respectTransparency false in
/-- The restriction transpose of the canonical comparison is the iterated pullback
transpose of its defining counit composite, followed by inverse restriction. -/
theorem pushforwardEtaleBaseChangeHom_restrict_homEquiv {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h_cart : IsPullback h f' f g) [Etale g] [Etale h] (F : X.Modules) :
    (restrictAdjunction g).homEquiv ((pushforward f).obj F)
        ((pushforward f').obj ((restrictFunctor h).obj F))
        (pushforwardEtaleBaseChangeHom h_cart F) =
      ((pullbackPushforwardAdjunction g).comp
        (pullbackPushforwardAdjunction f')).homEquiv ((pushforward f).obj F)
          ((restrictFunctor h).obj F)
          (baseChangeAdjoint h_cart.w F ≫ (restrictFunctorIsoPullback h).inv.app F) := by
  change (restrictAdjunction g).homEquiv _ _
    ((restrictFunctorIsoPullback g).hom.app ((pushforward f).obj F) ≫
      (baseChange h_cart.w).app F ≫
      (pushforward f').map ((restrictFunctorIsoPullback h).inv.app F)) = _
  rw [restrictAdjunction_homEquiv_isoPullback]
  rw [Adjunction.comp_homEquiv]
  change (pullbackPushforwardAdjunction g).homEquiv _ _
      ((baseChange h_cart.w).app F ≫
        (pushforward f').map ((restrictFunctorIsoPullback h).inv.app F)) =
    (pullbackPushforwardAdjunction g).homEquiv _ _
      ((pullbackPushforwardAdjunction f').homEquiv _ _
        (baseChangeAdjoint h_cart.w F ≫ (restrictFunctorIsoPullback h).inv.app F))
  have hb : (pullbackPushforwardAdjunction f').homEquiv _ _
      (baseChangeAdjoint h_cart.w F) = (baseChange h_cart.w).app F := by
    calc
      _ = (pullbackPushforwardAdjunction f').homEquiv _ _
          (((pullbackPushforwardAdjunction f').homEquiv _ _).symm
            ((baseChange h_cart.w).app F)) :=
        congrArg ((pullbackPushforwardAdjunction f').homEquiv _ _)
          (baseChange_adjoint h_cart.w F).symm
      _ = _ := ((pullbackPushforwardAdjunction f').homEquiv _ _).apply_symm_apply _
  rw [(pullbackPushforwardAdjunction f').homEquiv_naturality_right, hb]

set_option backward.isDefEq.respectTransparency false in
/-- The bottom edge of the unit square for the actual étale restriction adjunctions. -/
theorem pushforwardEtaleBaseChangeHom_unit_bottom {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h_cart : IsPullback h f' f g) [Etale g] [Etale h] (F : X.Modules) :
    (restrictAdjunction g).unit.app ((pushforward f).obj F) ≫
        (pushforward g).map (pushforwardEtaleBaseChangeHom h_cart F) =
      (pushforward f).map ((restrictAdjunction h).unit.app F) ≫
        (pushforwardComp h f).hom.app ((restrictFunctor h).obj F) ≫
        eqToHom (congrArg (fun e ↦ (pushforward e).obj ((restrictFunctor h).obj F))
          h_cart.w) ≫
        (pushforwardComp f' g).inv.app ((restrictFunctor h).obj F) := by
  change (restrictAdjunction g).homEquiv _ _
    (pushforwardEtaleBaseChangeHom h_cart F) = _
  rw [pushforwardEtaleBaseChangeHom_restrict_homEquiv h_cart F,
    baseChangeAdjoint_comp_homEquiv h_cart.w F ((restrictFunctor h).obj F)
      ((restrictFunctorIsoPullback h).inv.app F),
    restrictFunctorIsoPullback_inv_homEquiv h F]


section Cartesian

variable {X' X Y' Y : AlgebraicSpace S}
variable {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
variable (h_cart : IsPullback h f' f g) [Etale g]

set_option backward.isDefEq.respectTransparency false in
/-- The map to `X'` supplied by the cartesian square at a target chart. -/
def etaleBaseChangeLift (V : smallEtaleSite Y') :
    etaleBaseChangeSpace f ((etaleRestriction g).obj V) ⟶ X' :=
  h_cart.lift (etaleBaseChangeHom f ((etaleRestriction g).obj V))
    (etaleBaseChangeSnd f ((etaleRestriction g).obj V) ≫ V.hom)
    (by
      change pullback.fst _ _ ≫ homFunctor f =
        (pullback.snd _ _ ≫ homFunctor V.hom) ≫ homFunctor g
      have hp := pullback.condition (f := homFunctor f)
        (g := homFunctor ((etaleRestriction g).obj V).hom)
      change pullback.fst _ _ ≫ homFunctor f =
        pullback.snd _ _ ≫ (homFunctor V.hom ≫ homFunctor g) at hp
      exact hp.trans (Category.assoc _ _ _).symm)

/-- First projection of the cartesian lift, as a map of functors of points. -/
@[reassoc (attr := simp)]
theorem etaleBaseChangeLift_fst (V : smallEtaleSite Y') :
    homFunctor (etaleBaseChangeLift h_cart V) ≫ homFunctor h =
      etaleBaseChangeFst f ((etaleRestriction g).obj V) :=
  h_cart.lift_fst _ _ _

/-- Second projection of the cartesian lift, as a map of functors of points. -/
@[reassoc (attr := simp)]
theorem etaleBaseChangeLift_snd (V : smallEtaleSite Y') :
    homFunctor (etaleBaseChangeLift h_cart V) ≫ homFunctor f' =
      etaleBaseChangeSndNat f ((etaleRestriction g).obj V) ≫ homFunctor V.hom :=
  h_cart.lift_snd _ _ _

/-- The forward fibre-product comparison on functors of points. -/
def etaleBaseChangeRestrictionHomNat (V : smallEtaleSite Y') :
    etaleBaseChangeFunctorOfPoints f' V ⟶
      etaleBaseChangeFunctorOfPoints f ((etaleRestriction g).obj V) :=
  pullback.lift (etaleBaseChangeFst f' V ≫ homFunctor h)
    (etaleBaseChangeSndNat f' V) (by
      have hw : homFunctor h ≫ homFunctor f =
          homFunctor f' ≫ homFunctor g := h_cart.w
      dsimp only [etaleBaseChangeFst, etaleBaseChangeSndNat]
      change (pullback.fst _ _ ≫ homFunctor h) ≫ homFunctor f =
        pullback.snd _ _ ≫ (homFunctor V.hom ≫ homFunctor g)
      rw [Category.assoc, hw, ← Category.assoc, pullback.condition, Category.assoc]
      rfl)

/-- The reverse fibre-product comparison on functors of points. -/
def etaleBaseChangeRestrictionInvNat (V : smallEtaleSite Y') :
    etaleBaseChangeFunctorOfPoints f ((etaleRestriction g).obj V) ⟶
      etaleBaseChangeFunctorOfPoints f' V :=
  pullback.lift (homFunctor (etaleBaseChangeLift h_cart V))
    (etaleBaseChangeSndNat f ((etaleRestriction g).obj V))
    (etaleBaseChangeLift_snd h_cart V)

variable [Etale h]

set_option backward.isDefEq.respectTransparency false in
/-- Pasting the cartesian square with a chart pullback identifies its two fibre products.
Both directions are the specified pullback lifts. -/
def etaleBaseChangeRestrictionIso :
    etaleBaseChange f' ⋙ spacesEtaleRestriction h ≅
      etaleRestriction g ⋙ etaleBaseChange f :=
  NatIso.ofComponents
    (fun V ↦ MorphismProperty.Over.isoMk
      { hom := etaleBaseChangeRestrictionHomNat h_cart V
        inv := etaleBaseChangeRestrictionInvNat h_cart V
        hom_inv_id := by
          change etaleBaseChangeRestrictionHomNat h_cart V ≫
            etaleBaseChangeRestrictionInvNat h_cart V =
              𝟙 (etaleBaseChangeFunctorOfPoints f' V)
          apply pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
          · dsimp only [etaleBaseChangeRestrictionInvNat]
            rw [Category.assoc, pullback.lift_fst, Category.id_comp]
            apply h_cart.hom_ext (W := etaleBaseChangeSpace f' V)
            · change (etaleBaseChangeRestrictionHomNat h_cart V ≫
                homFunctor (etaleBaseChangeLift h_cart V)) ≫ homFunctor h =
                  etaleBaseChangeFst f' V ≫ homFunctor h
              simp [etaleBaseChangeRestrictionHomNat, etaleBaseChangeFst, Category.assoc]
            · change (etaleBaseChangeRestrictionHomNat h_cart V ≫
                homFunctor (etaleBaseChangeLift h_cart V)) ≫ homFunctor f' =
                  etaleBaseChangeFst f' V ≫ homFunctor f'
              simp [etaleBaseChangeRestrictionHomNat, etaleBaseChangeFst,
                etaleBaseChangeSndNat, Category.assoc, pullback.condition]
          · simp [etaleBaseChangeRestrictionHomNat, etaleBaseChangeRestrictionInvNat,
              etaleBaseChangeSndNat, Category.assoc]
        inv_hom_id := by
          change etaleBaseChangeRestrictionInvNat h_cart V ≫
            etaleBaseChangeRestrictionHomNat h_cart V =
              𝟙 (etaleBaseChangeFunctorOfPoints f ((etaleRestriction g).obj V))
          apply pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u) <;>
            simp [etaleBaseChangeRestrictionHomNat, etaleBaseChangeRestrictionInvNat,
              etaleBaseChangeFst, etaleBaseChangeSndNat, Category.assoc] }
      (by
        change etaleBaseChangeRestrictionHomNat h_cart V ≫
          etaleBaseChangeFst f ((etaleRestriction g).obj V) =
            etaleBaseChangeFst f' V ≫ homFunctor h
        exact pullback.lift_fst _ _ _))
    (by
      intro V W a
      apply MorphismProperty.Over.Hom.ext
      change etaleBaseChangeMapNat f' a ≫ etaleBaseChangeRestrictionHomNat h_cart W =
        etaleBaseChangeRestrictionHomNat h_cart V ≫
          etaleBaseChangeMapNat f ((etaleRestriction g).map a)
      apply pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u) <;>
        simp [etaleBaseChangeRestrictionHomNat, etaleRestriction_map,
          etaleBaseChangeMapNat, pullback.map, etaleBaseChangeFst,
          etaleBaseChangeSndNat, Category.assoc])

/-- Restriction and explicit small-chart extension commute. The inverse comes from the
existing restriction/extension isomorphisms, rather than an admitted mate-isomorphism. -/
def extensionEtaleRestrictionIso {A B : AlgebraicSpace S} (e : A ⟶ B) [Etale e] :
    EtaleTopos.extension B ⋙
        (spacesEtaleRestriction e).sheafPushforwardContinuous (Type u)
          (spacesEtaleTopology A) (spacesEtaleTopology B) ≅
      etaleRestrictionSheaf e (Type u) ⋙ EtaleTopos.extension A := by
  letI : (smallEtaleToSpaces A ⋙ spacesEtaleRestriction e).IsContinuous
      (smallEtaleTopology A) (spacesEtaleTopology B) :=
    Functor.isContinuous_comp _ _ (smallEtaleTopology A)
      (spacesEtaleTopology A) (spacesEtaleTopology B)
  letI : (etaleRestriction e ⋙ smallEtaleToSpaces B).IsContinuous
      (smallEtaleTopology A) (spacesEtaleTopology B) :=
    Functor.isContinuous_comp _ _ (smallEtaleTopology A)
      (smallEtaleTopology B) (spacesEtaleTopology B)
  let r := (spacesEtaleRestriction e).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology A) (spacesEtaleTopology B)
  let j := etaleRestrictionSheaf e (Type u)
  let c : r ⋙ EtaleTopos.restriction A ≅ EtaleTopos.restriction B ⋙ j :=
    (Functor.sheafPushforwardContinuousComp (smallEtaleToSpaces A)
      (spacesEtaleRestriction e) (Type u) (smallEtaleTopology A)
      (spacesEtaleTopology A) (spacesEtaleTopology B)) ≪≫
    Functor.sheafPushforwardContinuousIso (etaleRestriction_comp_inclusion e).symm
      (Type u) (smallEtaleTopology A) (spacesEtaleTopology B) ≪≫
    (Functor.sheafPushforwardContinuousComp (etaleRestriction e) (smallEtaleToSpaces B)
      (Type u) (smallEtaleTopology A) (smallEtaleTopology B) (spacesEtaleTopology B)).symm
  exact
    (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (EtaleTopos.extension B ⋙ r)
      (EtaleTopos.restrictionExtensionIso A) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (EtaleTopos.extensionRestrictionIso B) j ≪≫
        Functor.leftUnitor j)
      (EtaleTopos.extension A)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit extension/restriction comparison evaluates on a chart by its
specified postcomposition map. -/
theorem extensionEtaleRestrictionIso_hom_evaluation {A B : AlgebraicSpace S}
    (e : A ⟶ B) [Etale e] (Q : Sheaf (smallEtaleTopology B) (Type u))
    {W : spacesEtaleSite A} {U : smallEtaleSite A}
    (a : (smallEtaleToSpaces A).obj U ⟶ W) :
    ((extensionEtaleRestrictionIso e).hom.app Q).hom.app (Opposite.op W) ≫
        EtaleTopos.extensionEvaluation A ((etaleRestrictionSheaf e (Type u)).obj Q) a =
      EtaleTopos.extensionEvaluation B Q
        ((etaleRestriction_comp_inclusion e).hom.app U ≫
          (spacesEtaleRestriction e).map a) := by
  letI : (smallEtaleToSpaces A ⋙ spacesEtaleRestriction e).IsContinuous
      (smallEtaleTopology A) (spacesEtaleTopology B) :=
    Functor.isContinuous_comp _ _ (smallEtaleTopology A)
      (spacesEtaleTopology A) (spacesEtaleTopology B)
  letI : (etaleRestriction e ⋙ smallEtaleToSpaces B).IsContinuous
      (smallEtaleTopology A) (spacesEtaleTopology B) :=
    Functor.isContinuous_comp _ _ (smallEtaleTopology A)
      (smallEtaleTopology B) (spacesEtaleTopology B)
  let j := etaleRestrictionSheaf e (Type u)
  let r := (spacesEtaleRestriction e).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology A) (spacesEtaleTopology B)
  let N := r.obj ((EtaleTopos.extension B).obj Q)
  let t : (EtaleTopos.restriction A).obj N ≅
      j.obj ((EtaleTopos.restriction B).obj ((EtaleTopos.extension B).obj Q)) :=
    (Functor.sheafPushforwardContinuousIso (etaleRestriction_comp_inclusion e).symm
      (Type u) (smallEtaleTopology A) (spacesEtaleTopology B)).app
        ((EtaleTopos.extension B).obj Q)
  let α : (EtaleTopos.restriction A).obj N ≅ j.obj Q :=
    t ≪≫ j.mapIso ((EtaleTopos.extensionRestrictionIso B).app Q)
  have hi : (extensionEtaleRestrictionIso e).inv.app Q =
      (EtaleTopos.extension A).map α.inv ≫
        (EtaleTopos.restrictionExtensionIso A).inv.app N := by
    dsimp only [extensionEtaleRestrictionIso, α, t, Functor.mapIso]
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
      Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
      Functor.map_comp, Category.id_comp, Category.comp_id,
      Category.assoc]
    dsimp only [Functor.sheafPushforwardContinuousComp]
    simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
    erw [(EtaleTopos.extension A).map_id]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  have ha : α.hom.hom.app (Opposite.op U) =
      EtaleTopos.extensionEvaluation B Q
        ((etaleRestriction_comp_inclusion e).hom.app U) := by
    rfl
  have hv := EtaleTopos.extensionMap_evaluation A (j.obj Q) N α.inv a
  rw [← hi] at hv
  let H := ((extensionEtaleRestrictionIso e).hom.app Q).hom.app (Opposite.op W)
  let I := ((extensionEtaleRestrictionIso e).inv.app Q).hom.app (Opposite.op W)
  have hHI : H ≫ I = 𝟙 _ :=
    congrArg (fun k ↦ k.hom.app (Opposite.op W))
      ((extensionEtaleRestrictionIso e).hom_inv_id_app Q)
  have hα : α.inv.hom.app (Opposite.op U) ≫ α.hom.hom.app (Opposite.op U) = 𝟙 _ :=
    congrArg (fun k ↦ k.hom.app (Opposite.op U)) α.inv_hom_id
  change I ≫ N.obj.map a.op =
    EtaleTopos.extensionEvaluation A (j.obj Q) a ≫ α.inv.hom.app (Opposite.op U) at hv
  calc
    _ = (H ≫ EtaleTopos.extensionEvaluation A (j.obj Q) a) ≫
        (α.inv.hom.app (Opposite.op U) ≫ α.hom.hom.app (Opposite.op U)) := by
      rw [hα, Category.comp_id]
    _ = (H ≫ (I ≫ N.obj.map a.op)) ≫ α.hom.hom.app (Opposite.op U) := by
      rw [hv]
      simp only [Category.assoc]
    _ = N.obj.map a.op ≫ α.hom.hom.app (Opposite.op U) := by
      rw [← Category.assoc H I, hHI, Category.id_comp]
    _ = _ := by
      rw [ha]
      exact (EtaleTopos.extensionEvaluation_comp B Q
        ((etaleRestriction_comp_inclusion e).hom.app U)
        ((spacesEtaleRestriction e).map a)).symm

/-- The cartesian site isomorphism and restriction/extension comparisons induce the
base-change isomorphism for the actual type-valued direct image. -/
def typePushforwardEtaleBaseChangeIso :
    typePushforward f ⋙ etaleRestrictionSheaf g (Type u) ≅
      etaleRestrictionSheaf h (Type u) ⋙ typePushforward f' := by
  letI : (etaleRestriction g ⋙ etaleBaseChange f).IsContinuous
      (smallEtaleTopology Y') (spacesEtaleTopology X) :=
    Functor.isContinuous_comp _ _ (smallEtaleTopology Y')
      (smallEtaleTopology Y) (spacesEtaleTopology X)
  letI : (etaleBaseChange f' ⋙ spacesEtaleRestriction h).IsContinuous
      (smallEtaleTopology Y') (spacesEtaleTopology X) :=
    Functor.isContinuous_comp _ _ (smallEtaleTopology Y')
      (spacesEtaleTopology X') (spacesEtaleTopology X)
  let p := (etaleBaseChange f').sheafPushforwardContinuous (Type u)
    (smallEtaleTopology Y') (spacesEtaleTopology X')
  let r := (spacesEtaleRestriction h).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology X') (spacesEtaleTopology X)
  let c :=
    (Functor.sheafPushforwardContinuousComp (etaleRestriction g) (etaleBaseChange f)
      (Type u) (smallEtaleTopology Y') (smallEtaleTopology Y)
      (spacesEtaleTopology X)) ≪≫
    Functor.sheafPushforwardContinuousIso (etaleBaseChangeRestrictionIso h_cart).symm
      (Type u) (smallEtaleTopology Y') (spacesEtaleTopology X) ≪≫
    (Functor.sheafPushforwardContinuousComp (etaleBaseChange f') (spacesEtaleRestriction h)
      (Type u) (smallEtaleTopology Y') (spacesEtaleTopology X') (spacesEtaleTopology X)).symm
  exact
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (EtaleTopos.extension X) c ≪≫
    (Functor.associator _ r p).symm ≪≫
    Functor.isoWhiskerRight (extensionEtaleRestrictionIso h) p ≪≫
    Functor.associator _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The geometric type-valued comparison is determined on every scheme chart by
the specified cartesian fibre-product map. -/
theorem typePushforwardEtaleBaseChangeIso_hom_evaluation
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (V : smallEtaleSite Y')
    {U : smallEtaleSite X'}
    (a : (smallEtaleToSpaces X').obj U ⟶ (etaleBaseChange f').obj V) :
    ((typePushforwardEtaleBaseChangeIso h_cart).hom.app Q).hom.app (Opposite.op V) ≫
        EtaleTopos.extensionEvaluation X'
          ((etaleRestrictionSheaf h (Type u)).obj Q) a =
      EtaleTopos.extensionEvaluation X Q
        ((etaleRestriction_comp_inclusion h).hom.app U ≫
          (spacesEtaleRestriction h).map a ≫
          (etaleBaseChangeRestrictionIso h_cart).hom.app V) := by
  let E := (EtaleTopos.extension X).obj Q
  let b := (etaleBaseChangeRestrictionIso h_cart).hom.app V
  have hc : ((typePushforwardEtaleBaseChangeIso h_cart).hom.app Q).hom.app
        (Opposite.op V) =
      E.obj.map b.op ≫ ((extensionEtaleRestrictionIso h).hom.app Q).hom.app
        (Opposite.op ((etaleBaseChange f').obj V)) := by
    dsimp only [typePushforwardEtaleBaseChangeIso]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id]
    rfl
  rw [hc, Category.assoc, extensionEtaleRestrictionIso_hom_evaluation]
  simpa only [Category.assoc] using (EtaleTopos.extensionEvaluation_comp X Q
    ((etaleRestriction_comp_inclusion h).hom.app U ≫
      (spacesEtaleRestriction h).map a) b).symm

/-- Base change on underlying sheaves, retaining both explicit directions. -/
def pushforwardEtaleBaseChangeUnderlyingIso :
    (pushforward f ⋙ restrictFunctor g) ⋙
        Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y') ≅
      (restrictFunctor h ⋙ pushforward f') ⋙
        Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y') :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (restrictFunctorIsoInverseImage g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (typePushforwardEtaleBaseChangeIso h_cart) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictFunctorIsoInverseImage h).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f')).symm ≪≫
    (Functor.associator _ _ _).symm

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Chart projections of the original geometric underlying comparison. The
restriction and forgetful transports on both sides remain the specified maps. -/
theorem pushforwardEtaleBaseChangeUnderlyingIso_hom_evaluation (F : X.Modules)
    (V : smallEtaleSite Y') {U : smallEtaleSite X'}
    (a : (smallEtaleToSpaces X').obj U ⟶ (etaleBaseChange f').obj V) :
    ((pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom.app F).hom.app (Opposite.op V) ≫
        ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f')).hom.app
          ((restrictFunctor h).obj F)).hom.app (Opposite.op V) ≫
        EtaleTopos.extensionEvaluation X'
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj
            ((restrictFunctor h).obj F)) a =
      ((restrictFunctorIsoInverseImage g).hom.app ((pushforward f).obj F)).hom.app
          (Opposite.op V) ≫
        ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app F).hom.app
          (Opposite.op ((etaleRestriction g).obj V)) ≫
        EtaleTopos.extensionEvaluation X
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F)
          ((etaleRestriction_comp_inclusion h).hom.app U ≫
            (spacesEtaleRestriction h).map a ≫
            (etaleBaseChangeRestrictionIso h_cart).hom.app V) ≫
        ((restrictFunctorIsoInverseImage h).inv.app F).hom.app (Opposite.op U) := by
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F
  let R := (restrictFunctor h).obj F
  let G := (restrictFunctorIsoInverseImage g).hom.app ((pushforward f).obj F)
  let D := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app F
  let B := (typePushforwardEtaleBaseChangeIso h_cart).hom.app Q
  let L := (restrictFunctorIsoInverseImage h).inv.app F
  let E := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f')).inv.app R
  have hc : (pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom.app F =
      G ≫ (etaleRestrictionSheaf g (Type u)).map D ≫ B ≫ (typePushforward f').map L ≫ E := by
    dsimp only [pushforwardEtaleBaseChangeUnderlyingIso]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id]
    rfl
  have hp := congrArg (fun k ↦ k.hom.app (Opposite.op V)) hc
  change ((pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom.app F).hom.app
      (Opposite.op V) =
    G.hom.app (Opposite.op V) ≫ D.hom.app (Opposite.op ((etaleRestriction g).obj V)) ≫
      B.hom.app (Opposite.op V) ≫
      ((EtaleTopos.extension X').map L).hom.app (Opposite.op ((etaleBaseChange f').obj V)) ≫
      E.hom.app (Opposite.op V) at hp
  have he : E.hom.app (Opposite.op V) ≫
      ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f')).hom.app R).hom.app
        (Opposite.op V) = 𝟙 _ :=
    congrArg (fun k ↦ k.hom.app (Opposite.op V))
      ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f')).inv_hom_id_app R)
  rw [hp]
  simp only [Category.assoc]
  rw [← Category.assoc (E.hom.app (Opposite.op V)), he, Category.id_comp]
  have hn := EtaleTopos.extensionEvaluation_naturality X'
    (M := (etaleRestrictionSheaf h (Type u)).obj Q)
    (N := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj R) L a
  have h₁ := congrArg (fun z ↦ G.hom.app (Opposite.op V) ≫
    D.hom.app (Opposite.op ((etaleRestriction g).obj V)) ≫
      B.hom.app (Opposite.op V) ≫ z) hn
  refine h₁.trans ?_
  have h₂ := congrArg (fun z ↦ G.hom.app (Opposite.op V) ≫
    D.hom.app (Opposite.op ((etaleRestriction g).obj V)) ≫ z ≫
      L.hom.app (Opposite.op U))
    (typePushforwardEtaleBaseChangeIso_hom_evaluation h_cart Q V a)
  simpa only [Category.assoc] using h₂

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- All chart projections characterize the specified geometric comparison.
This reduces identification with a second comparison to its actual chart maps. -/
theorem pushforwardEtaleBaseChangeUnderlyingIso_hom_ext
    (α : (pushforward f ⋙ restrictFunctor g) ⋙
        Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y') ⟶
      (restrictFunctor h ⋙ pushforward f') ⋙
        Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y'))
    (hα : ∀ (F : X.Modules) (V : smallEtaleSite Y') (U : smallEtaleSite X')
      (a : (smallEtaleToSpaces X').obj U ⟶ (etaleBaseChange f').obj V),
      (α.app F).hom.app (Opposite.op V) ≫
          ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f')).hom.app
            ((restrictFunctor h).obj F)).hom.app (Opposite.op V) ≫
          EtaleTopos.extensionEvaluation X'
            ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj
              ((restrictFunctor h).obj F)) a =
        ((pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom.app F).hom.app
            (Opposite.op V) ≫
          ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f')).hom.app
            ((restrictFunctor h).obj F)).hom.app (Opposite.op V) ≫
          EtaleTopos.extensionEvaluation X'
            ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj
              ((restrictFunctor h).obj F)) a) :
    α = (pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom := by
  ext F V x
  let R : X'.Modules := (restrictFunctor h).obj F
  let Q : Sheaf (smallEtaleTopology X') (Type u) :=
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj R
  let W := (@etaleBaseChange S X' Y' f').obj V.unop
  let e := (RingedSite.ToposHom.ModulePushforward.forgetIso
    (@ringedToposHom S X' Y' f')).app R
  let p := (α.app F).hom.app V ≫ e.hom.hom.app V
  let q := ((pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom.app F).hom.app V ≫
    e.hom.hom.app V
  let c := (EtaleTopos.allChartCone X' Q W).extend q
  have hp : p = EtaleTopos.allChartLift X' Q W c := by
    apply EtaleTopos.allChartLift_uniq X' Q W c p
    intro a
    change p ≫ EtaleTopos.extensionEvaluation X' Q a.hom.unop =
      q ≫ EtaleTopos.extensionEvaluation X' Q a.hom.unop
    simpa only [p, q, e, R, Q, Opposite.op_unop, Iso.app_hom, Category.assoc] using
      hα F V.unop a.right.unop a.hom.unop
  have hq : q = EtaleTopos.allChartLift X' Q W c :=
    EtaleTopos.allChartLift_uniq X' Q W c q (fun _ ↦ rfl)
  have he : e.hom.hom.app V ≫ e.inv.hom.app V = 𝟙 _ :=
    congrArg (fun k ↦ k.hom.app V) e.hom_inv_id
  have hm := congrArg (fun k ↦ k ≫ e.inv.hom.app V) (hp.trans hq.symm)
  change ((α.app F).hom.app V ≫ e.hom.hom.app V) ≫ e.inv.hom.app V =
    (((pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom.app F).hom.app V ≫
      e.hom.hom.app V) ≫ e.inv.hom.app V at hm
  have h : (α.app F).hom.app V =
      ((pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom.app F).hom.app V := by
    simp only [Category.assoc] at hm
    erw [he, Category.comp_id, Category.comp_id] at hm
    exact hm
  exact ConcreteCategory.congr_hom h x

section CanonicalComparison

open Opposite

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_unit_graph {X Y : AlgebraicSpace S} (e : X ⟶ Y) [Etale e]
    (M : Y.Modules) (U : smallEtaleSite X) :
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
      ((restrictAdjunction e).unit.app M)).hom.app
        (op ((restrictPostcompose e).obj U)) ≫
      EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
          ((restrictFunctor e).obj M)) (restrictGraphOver e U) = 𝟙 _ := by
  exact restrictAdjunction_unit_graph e M U

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
private theorem etaleComparison_inclusion_inv_fst {X Y : AlgebraicSpace S} (e : X ⟶ Y)
    (P : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback e).inv.app P).left ≫
      pullback.fst P.hom e = etaleBaseChangeSnd e P := by
  change pullback.lift _ _ _ ≫ pullback.fst P.hom e = _
  exact pullback.lift_fst _ _ _
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
private theorem etaleComparison_inclusion_inv_snd {X Y : AlgebraicSpace S} (e : X ⟶ Y)
    (P : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback e).inv.app P).left ≫
      pullback.snd P.hom e = etaleBaseChangeHom e P := by
  change pullback.lift _ _ _ ≫ pullback.snd P.hom e = _
  exact pullback.lift_snd _ _ _
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
private theorem etaleComparison_inclusion_hom_fst {X Y : AlgebraicSpace S} (e : X ⟶ Y)
    (P : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback e).hom.app P).left ≫
      etaleBaseChangeHom e P = pullback.snd P.hom e := by
  change pullback.lift _ _ _ ≫ pullback.fst (homFunctor e) (homFunctor P.hom) = _
  exact pullback.lift_fst _ _ _
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
private theorem etaleComparison_inclusion_hom_snd {X Y : AlgebraicSpace S} (e : X ⟶ Y)
    (P : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback e).hom.app P).left ≫
      etaleBaseChangeSnd e P = pullback.fst P.hom e := by
  change pullback.lift _ _ _ ≫ pullback.snd (homFunctor e) (homFunctor P.hom) = _
  exact pullback.lift_snd _ _ _
/-- The two projections of a chart over the composite satisfy the outer
base-change equation after postcomposing its source along the first morphism. -/
theorem restrictionCompOuterChart_condition {X Y Z : AlgebraicSpace S}
    (e : X ⟶ Y) (d : Y ⟶ Z) (W : smallEtaleSite Z) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W) :
    (U.hom ≫ e) ≫ d =
      (c.left ≫ etaleBaseChangeSnd (e ≫ d) W) ≫ W.hom := by
  have h := congrArg
    (fun k : etaleBaseChangeSpace (e ≫ d) W ⟶ Z ↦ c.left ≫ k)
    (etaleBaseChange_isPullback (e ≫ d) W).w
  exact (Category.assoc U.hom e d).trans
    ((congrArg (fun k : ofOver U.left ⟶ X ↦ k ≫ (e ≫ d)) c.w.symm).trans
      ((Category.assoc c.left (etaleBaseChangeHom (e ≫ d) W) (e ≫ d)).trans
        (h.trans (Category.assoc c.left (etaleBaseChangeSnd (e ≫ d) W) W.hom).symm)))

/-- The outer chart of a composite pullback, constructed by the actual
pointwise pullback lift; the inner chart is the restriction graph. -/
def restrictionCompOuterChart {X Y Z : AlgebraicSpace S}
    (e : X ⟶ Y) [Etale e] (d : Y ⟶ Z) (W : smallEtaleSite Z) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W) :
    (smallEtaleToSpaces Y).obj ((restrictPostcompose e).obj U) ⟶
      (etaleBaseChange d).obj W :=
  MorphismProperty.Over.homMk
    (pullback.lift (f := homFunctor d) (g := homFunctor W.hom)
      (U.hom ≫ e : (ofOver U.left).functorOfPoints ⟶ Y.functorOfPoints)
      (c.left ≫ etaleBaseChangeSnd (e ≫ d) W)
      (restrictionCompOuterChart_condition e d W c))
    (pullback.lift_fst (f := homFunctor d) (g := homFunctor W.hom) _ _ _)

/-- The outer chart retains the source structure morphism after postcomposition. -/
theorem restrictionCompOuterChart_fst {X Y Z : AlgebraicSpace S}
    (e : X ⟶ Y) [Etale e] (d : Y ⟶ Z) (W : smallEtaleSite Z) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W) :
    (restrictionCompOuterChart e d W c).left ≫ etaleBaseChangeHom d W = U.hom ≫ e :=
  pullback.lift_fst (f := homFunctor d) (g := homFunctor W.hom) _ _ _

/-- The outer chart retains the original map to the target scheme. -/
theorem restrictionCompOuterChart_snd {X Y Z : AlgebraicSpace S}
    (e : X ⟶ Y) [Etale e] (d : Y ⟶ Z) (W : smallEtaleSite Z) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W) :
    (restrictionCompOuterChart e d W c).left ≫ etaleBaseChangeSnd d W =
      c.left ≫ etaleBaseChangeSnd (e ≫ d) W :=
  pullback.lift_snd (f := homFunctor d) (g := homFunctor W.hom) _ _ _

/-- The outer chart is uniquely characterized by its target-scheme projection;
its source projection is already fixed by being a morphism over the middle space. -/
theorem restrictionCompOuterChart_unique {X Y Z : AlgebraicSpace S}
    (e : X ⟶ Y) [Etale e] (d : Y ⟶ Z) (W : smallEtaleSite Z) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W)
    (a : (smallEtaleToSpaces Y).obj ((restrictPostcompose e).obj U) ⟶
      (etaleBaseChange d).obj W)
    (ha : a.left ≫ etaleBaseChangeSnd d W = c.left ≫ etaleBaseChangeSnd (e ≫ d) W) :
    a = restrictionCompOuterChart e d W c := by
  apply MorphismProperty.Over.Hom.ext
  apply (etaleBaseChange_isPullback d W).hom_ext
  · exact a.w.trans (restrictionCompOuterChart_fst e d W c).symm
  · exact ha.trans (restrictionCompOuterChart_snd e d W c).symm

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_comp_chart {X Y Z : AlgebraicSpace S} (e : X ⟶ Y) (d : Y ⟶ Z)
    (W : smallEtaleSite Z) {P : smallEtaleSite Y} {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces Y).obj P ⟶ (etaleBaseChange d).obj W)
    (b : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange e).obj P)
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W)
    (hc : c.left ≫ etaleBaseChangeSnd (e ≫ d) W =
      b.left ≫ etaleBaseChangeSnd e P ≫ a.left ≫ etaleBaseChangeSnd d W) :
    c ≫ (smallEtaleInclusion_comp_spacesEtalePullback (e ≫ d)).inv.app W ≫
      (spacesEtalePullbackComp e d).hom.app ((smallEtaleToSpaces Z).obj W) ≫
      (spacesEtalePullback e).map ((smallEtaleInclusion_comp_spacesEtalePullback d).hom.app W) =
    b ≫ (smallEtaleInclusion_comp_spacesEtalePullback e).inv.app P ≫
      (spacesEtalePullback e).map a := by
  have ha : a.left ≫ etaleBaseChangeHom d W = P.hom := a.w
  have hb : b.left ≫ etaleBaseChangeHom e P = U.hom := b.w
  have hc' : c.left ≫ etaleBaseChangeHom (e ≫ d) W = U.hom := c.w
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · simp only [MorphismProperty.Comma.comp_left, MorphismProperty.Over.pullback_map_left,
      Category.assoc, pullback.lift_fst]
    apply (etaleBaseChange_isPullback d W).hom_ext
    · simp only [Category.assoc, etaleComparison_inclusion_hom_fst]
      suffices hz : c.left ≫ etaleBaseChangeHom (e ≫ d) W ≫ e =
          b.left ≫ etaleBaseChangeSnd e P ≫ a.left ≫ etaleBaseChangeHom d W by
        simpa [spacesEtalePullbackComp, MorphismProperty.Over.pullbackComp_hom_app_left,
          Category.assoc] using hz
      calc
        _ = U.hom ≫ e := by rw [← Category.assoc, hc']
        _ = (b.left ≫ etaleBaseChangeHom e P) ≫ e :=
          congrArg (fun t ↦ t ≫ e) hb.symm
        _ = b.left ≫ etaleBaseChangeSnd e P ≫ P.hom := by
          rw [Category.assoc, (etaleBaseChange_isPullback e P).w]
        _ = _ := by rw [ha]
    · simp [spacesEtalePullbackComp, MorphismProperty.Over.pullbackComp_hom_app_left,
        Category.assoc, hc]
  · simp only [MorphismProperty.Comma.comp_left, MorphismProperty.Over.pullback_map_left,
      Category.assoc, pullback.lift_snd]
    simpa [spacesEtalePullbackComp, MorphismProperty.Over.pullbackComp_hom_app_left,
      Category.assoc] using hc'.trans hb.symm
/-- The fixed direct-image composition map factors every composite chart
through the explicit outer chart and the inner restriction graph. -/
theorem typePushforwardComp_restriction_graph_evaluation {X Y Z : AlgebraicSpace S}
    (e : X ⟶ Y) [Etale e] (d : Y ⟶ Z)
    (Q : Sheaf (smallEtaleTopology X) (Type u)) (W : smallEtaleSite Z)
    {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W) :
    ((typePushforwardComp e d).hom.app Q).hom.app (op W) ≫
        EtaleTopos.extensionEvaluation X Q c =
      EtaleTopos.extensionEvaluation Y ((typePushforward e).obj Q)
          (restrictionCompOuterChart e d W c) ≫
        EtaleTopos.extensionEvaluation X Q (restrictGraphOver e U) := by
  refine typePushforwardComp_evaluation e d Q W
    (restrictionCompOuterChart e d W c) (restrictGraphOver e U) c ?_
  apply etaleComparison_comp_chart
  have hg : (restrictGraphOver e U).left ≫
      etaleBaseChangeSnd e ((restrictPostcompose e).obj U) = 𝟙 _ :=
    pullback.lift_snd (f := homFunctor e)
      (g := homFunctor ((restrictPostcompose e).obj U).hom) _ _ _
  rw [← Category.assoc (restrictGraphOver e U).left, hg]
  exact (restrictionCompOuterChart_snd e d W c).symm.trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The outer chart and the composite chart induce the same restriction map. -/
theorem restrictionComp_unitConeπ {X Y Z : AlgebraicSpace S}
    (e : X ⟶ Y) [Etale e] (d : Y ⟶ Z) [Etale d]
    (M : Z.Modules) (W : smallEtaleSite Z) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W) :
    restrictAdjunctionUnitConeπ d M W
        (StructuredArrow.mk (restrictionCompOuterChart e d W c).op) =
      restrictAdjunctionUnitConeπ (e ≫ d) M W (StructuredArrow.mk c.op) := by
  let a := restrictionCompOuterChart e d W c
  have hs : restrictPostcomposeHomOfSquare d
        (etaleSquareOfArrow d W (StructuredArrow.mk a.op)) =
      restrictPostcomposeHomOfSquare (e ≫ d)
        (etaleSquareOfArrow (e ≫ d) W (StructuredArrow.mk c.op)) := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    change yonedaEquiv (a.left ≫ etaleBaseChangeSnd d W) =
      yonedaEquiv (c.left ≫ etaleBaseChangeSnd (e ≫ d) W)
    exact congrArg (fun k ↦ yonedaEquiv k) (restrictionCompOuterChart_snd e d W c)
  let F := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).obj M
  change F.obj.map
      (restrictPostcomposeHomOfSquare d
        (etaleSquareOfArrow d W (StructuredArrow.mk a.op))).op =
    F.obj.map
      (restrictPostcomposeHomOfSquare (e ≫ d)
        (etaleSquareOfArrow (e ≫ d) W (StructuredArrow.mk c.op))).op
  exact congrArg
    (fun k : (restrictPostcompose (e ≫ d)).obj U ⟶ W ↦ F.obj.map k.op) hs

private theorem restrictionComp_unit_evaluation_of_faces {C₀ : Type*} [Category* C₀]
    {A B C D E H : C₀} {η : A ⟶ B} {b : B ⟶ C} {k : C ⟶ D} {v : D ⟶ E}
    {a : C ⟶ H} {w : H ⟶ E} {r : B ⟶ E} {u : E ⟶ H} {p : A ⟶ E}
    (hc : k ≫ v = a ≫ w) (hn : b ≫ a = r ≫ u) (hu : u ≫ w = 𝟙 E)
    (hp : η ≫ r = p) : η ≫ b ≫ k ≫ v = p := by
  rw [hc, ← Category.assoc b, hn]
  simp only [Category.assoc, hu, Category.comp_id, hp]

set_option backward.isDefEq.respectTransparency false in
/-- Two actual restriction units followed by the fixed type direct-image comparison
have the same evaluation as the restriction unit of the composite. -/
theorem restrictionComp_unit_evaluation {X Y Z : AlgebraicSpace S}
    (e : X ⟶ Y) [Etale e] (d : Y ⟶ Z) [Etale d]
    (M : Z.Modules) (W : smallEtaleSite Z) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (e ≫ d)).obj W) :
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map
        ((restrictAdjunction d).unit.app M)).hom.app (op W) ≫
      ((typePushforward d).map
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
          ((restrictAdjunction e).unit.app ((restrictFunctor d).obj M)))).hom.app (op W) ≫
      ((typePushforwardComp e d).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
          ((restrictFunctor e).obj ((restrictFunctor d).obj M)))).hom.app (op W) ≫
      EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
          ((restrictFunctor e).obj ((restrictFunctor d).obj M))) c =
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map
        ((restrictAdjunction (e ≫ d)).unit.app M)).hom.app (op W) ≫
      EtaleTopos.extensionEvaluation X
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
          ((restrictFunctor (e ≫ d)).obj M)) c := by
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
    ((restrictFunctor e).obj ((restrictFunctor d).obj M))
  let a := restrictionCompOuterChart e d W c
  let α : (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).obj
      ((restrictFunctor d).obj M) ⟶ (typePushforward e).obj Q :=
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
      ((restrictAdjunction e).unit.app ((restrictFunctor d).obj M))
  have hc := typePushforwardComp_restriction_graph_evaluation e d Q W c
  have hn := typePushforward_map_evaluation d α W a
  have hg := restrictAdjunction_unit_graph e ((restrictFunctor d).obj M) U
  have hd := restrictAdjunction_unit_evaluation d M W a
  have hed := restrictAdjunction_unit_evaluation (e ≫ d) M W c
  have hp := hd.trans ((restrictionComp_unitConeπ e d M W c).trans hed.symm)
  exact restrictionComp_unit_evaluation_of_faces hc hn hg hp

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_restrict_hom_id {A B : AlgebraicSpace S} (e : A ⟶ B) [Etale e]
    (M : B.Modules) (U : smallEtaleSite A) :
    ((restrictFunctorIsoInverseImage e).hom.app M).hom.app (op U) = 𝟙 _ := by
  rw [restrictFunctorIsoInverseImage_spec]
  have he : (restrictPostcomposeIso e).hom.app U = 𝟙 ((restrictPostcompose e).obj U) := rfl
  rw [he]
  exact ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf B)).obj M).obj.map_id _
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_restrict_inv_id {A B : AlgebraicSpace S} (e : A ⟶ B) [Etale e]
    (M : B.Modules) (U : smallEtaleSite A) :
    ((restrictFunctorIsoInverseImage e).inv.app M).hom.app (op U) = 𝟙 _ := by
  have h := congrArg (fun k ↦ k.hom.app (op U))
    ((restrictFunctorIsoInverseImage e).inv_hom_id_app M)
  change ((restrictFunctorIsoInverseImage e).inv.app M).hom.app (op U) ≫
    ((restrictFunctorIsoInverseImage e).hom.app M).hom.app (op U) = 𝟙 _ at h
  rw [etaleComparison_restrict_hom_id, Category.comp_id] at h
  exact h
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_pushforward_map {A B : AlgebraicSpace S} (e : A ⟶ B)
    {M N : A.Modules} (k : M ⟶ N) :
    (Sheaf.InternalModule.ToInternal.underlying (structureSheaf B)).map
      ((pushforward e).map k) =
    (typePushforward e).map ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).map k) := by
  have hn := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom e)).hom.naturality k
  simp only [pullbackComparison_forget_hom] at hn
  exact (Category.comp_id _).symm.trans (hn.trans (Category.id_comp _))
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_comp_hom {A B C : AlgebraicSpace S} (e : A ⟶ B) (d : B ⟶ C)
    (M : A.Modules) (V : smallEtaleSite C) :
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf C)).map
      ((pushforwardComp e d).hom.app M)).hom.app (op V) =
    ((typePushforwardComp e d).hom.app
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).obj M)).hom.app (op V) := by
  ext x
  exact pushforwardComp_hom_app e d M (op V) x
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_comp_inv {A B C : AlgebraicSpace S} (e : A ⟶ B) (d : B ⟶ C)
    (M : A.Modules) (V : smallEtaleSite C) :
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf C)).map
      ((pushforwardComp e d).inv.app M)).hom.app (op V) =
    ((typePushforwardComp e d).inv.app
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).obj M)).hom.app (op V) := by
  apply (cancel_mono (((typePushforwardComp e d).hom.app
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).obj M)).hom.app (op V))).mp
  rw [← etaleComparison_comp_hom e d M V]
  have h := congrArg (fun k ↦
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf C)).map k).hom.app (op V))
    ((pushforwardComp e d).inv_hom_id_app M)
  have h' := congrArg (fun k ↦ k.hom.app (op V))
    ((typePushforwardComp e d).inv_hom_id_app
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).obj M))
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
  change ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf C)).map
    ((pushforwardComp e d).inv.app M)).hom.app (op V) ≫
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf C)).map
      ((pushforwardComp e d).hom.app M)).hom.app (op V) = 𝟙 _ at h
  rw [etaleComparison_comp_hom e d M V] at h ⊢
  change _ = 𝟙 _ at h'
  exact h.trans h'.symm
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_transport {A B : AlgebraicSpace S} (e d : A ⟶ B) (w : e = d)
    (M : A.Modules) (V : smallEtaleSite B) {U : smallEtaleSite A}
    (c : (smallEtaleToSpaces A).obj U ⟶ (etaleBaseChange e).obj V) :
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf B)).map
      (eqToHom (congrArg (fun t ↦ (pushforward t).obj M) w))).hom.app (op V) ≫
      EtaleTopos.extensionEvaluation A
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).obj M)
        (c ≫ eqToHom (congrArg (fun t ↦ (etaleBaseChange t).obj V) w)) =
    EtaleTopos.extensionEvaluation A
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).obj M) c := by
  subst d
  simp

private theorem etaleComparison_chart_calculation {C : Type*} [Category* C]
    {A B C₁ D E F G H J : C}
    {a : A ⟶ B} {b : B ⟶ C₁} {eg : C₁ ⟶ D} {ea : D ⟶ E} {β : A ⟶ D}
    {p : A ⟶ F} {ch : F ⟶ G} {t : G ⟶ H} {ci : H ⟶ C₁}
    {et : H ⟶ E} {ec : G ⟶ E} {eb : F ⟶ J} {r : J ⟶ E}
    {q : A ⟶ E} {η : E ⟶ J}
    (hl : a ≫ b ≫ eg ≫ ea = β ≫ ea)
    (hb : a ≫ b = p ≫ ch ≫ t ≫ ci)
    (hi : ci ≫ eg ≫ ea = et) (he : t ≫ et = ec)
    (hh : ch ≫ ec = eb ≫ r) (hn : p ≫ eb = q ≫ η)
    (hu : η ≫ r = 𝟙 E) : β ≫ ea = q := by
  calc
    _ = a ≫ b ≫ eg ≫ ea := hl.symm
    _ = (p ≫ ch ≫ t ≫ ci) ≫ eg ≫ ea :=
      by simpa only [Category.assoc] using congrArg (fun z ↦ z ≫ eg ≫ ea) hb
    _ = p ≫ ch ≫ t ≫ et := by simp only [Category.assoc, hi]
    _ = p ≫ ch ≫ ec := by rw [he]
    _ = p ≫ eb ≫ r := by rw [hh]
    _ = q ≫ η ≫ r := by rw [← Category.assoc, hn, Category.assoc]
    _ = q := by rw [hu, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
private theorem etaleComparison_graph_snd {A B : AlgebraicSpace S} (e : A ⟶ B) [Etale e]
    (U : smallEtaleSite A) :
    (restrictGraphOver e U).left ≫
      etaleBaseChangeSnd e ((restrictPostcompose e).obj U) = 𝟙 (ofOver U.left) := by
  change pullback.lift _ _ _ ≫ pullback.snd (homFunctor e)
    (homFunctor ((restrictPostcompose e).obj U).hom) = _
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_transport_snd {A B : AlgebraicSpace S} (e d : A ⟶ B)
    (w : e = d) (V : smallEtaleSite B) {U : smallEtaleSite A}
    (c : (smallEtaleToSpaces A).obj U ⟶ (etaleBaseChange e).obj V) :
    (c ≫ eqToHom (congrArg (fun t ↦ (etaleBaseChange t).obj V) w)).left ≫
      etaleBaseChangeSnd d V = c.left ≫ etaleBaseChangeSnd e V := by
  subst d
  simp

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem etaleComparison_chart {X' X Y' Y : AlgebraicSpace S}
    {h : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h_cart : IsPullback h f' f g) [Etale g] [Etale h]
    (F : X.Modules) (V : smallEtaleSite Y') {U : smallEtaleSite X'}
    (a : (smallEtaleToSpaces X').obj U ⟶ (etaleBaseChange f').obj V) :
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y')).map
      (pushforwardEtaleBaseChangeHom h_cart F)).hom.app (op V) ≫
      EtaleTopos.extensionEvaluation X'
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj
          ((restrictFunctor h).obj F)) a =
    EtaleTopos.extensionEvaluation X
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F)
      ((etaleRestriction_comp_inclusion h).hom.app U ≫
        (spacesEtaleRestriction h).map a ≫
        (etaleBaseChangeRestrictionIso h_cart).hom.app V) := by
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F
  let R := (restrictFunctor h).obj F
  let N := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj R
  let B := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y')).map
    (pushforwardEtaleBaseChangeHom h_cart F)
  let W := (restrictPostcompose g).obj V
  let P := (restrictPostcompose h).obj U
  let b : (smallEtaleToSpaces X).obj P ⟶ (etaleBaseChange f).obj W :=
    (etaleRestriction_comp_inclusion h).hom.app U ≫
      (spacesEtaleRestriction h).map a ≫
      (etaleBaseChangeRestrictionIso h_cart).hom.app V
  have aw : a.left ≫ etaleBaseChangeHom f' V = U.hom := a.w
  have cw : U.hom ≫ (f' ≫ g) =
      (a.left ≫ etaleBaseChangeSnd f' V) ≫ W.hom := by
    calc
      _ = (a.left ≫ etaleBaseChangeHom f' V) ≫ f' ≫ g := by rw [aw]
      _ = _ := by
        change (a.left ≫ etaleBaseChangeHom f' V) ≫ f' ≫ g =
          (a.left ≫ etaleBaseChangeSnd f' V) ≫ (V.hom ≫ g)
        simpa only [Category.assoc] using
          congrArg (fun k ↦ a.left ≫ k ≫ g) (etaleBaseChange_isPullback f' V).w
  let t : (smallEtaleToSpaces X').obj U ⟶ (etaleBaseChange (f' ≫ g)).obj W :=
    MorphismProperty.Over.homMk
      ((etaleBaseChange_isPullback (f' ≫ g) W).lift U.hom
        (a.left ≫ etaleBaseChangeSnd f' V) cw)
      ((etaleBaseChange_isPullback (f' ≫ g) W).lift_fst _ _ _)
  let c : (smallEtaleToSpaces X').obj U ⟶ (etaleBaseChange (h ≫ f)).obj W :=
    t ≫ eqToHom (congrArg (fun e ↦ (etaleBaseChange e).obj W) h_cart.w.symm)
  have ht : t.left ≫ etaleBaseChangeSnd (f' ≫ g) W =
      a.left ≫ etaleBaseChangeSnd f' V :=
    (etaleBaseChange_isPullback (f' ≫ g) W).lift_snd _ _ _
  have hb : b.left ≫ etaleBaseChangeSnd f W =
      a.left ≫ etaleBaseChangeSnd f' V := by
    change ((𝟙 (ofOver U.left)) ≫ a.left ≫
      etaleBaseChangeRestrictionHomNat h_cart V) ≫ etaleBaseChangeSnd f W = _
    simp only [Category.id_comp, Category.assoc]
    have hs : etaleBaseChangeRestrictionHomNat h_cart V ≫
        etaleBaseChangeSndNat f W = etaleBaseChangeSndNat f' V :=
      pullback.lift_snd _ _ _
    exact congrArg (fun k ↦ a.left ≫ k) hs
  have hc : c.left ≫ etaleBaseChangeSnd (h ≫ f) W =
      a.left ≫ etaleBaseChangeSnd f' V :=
    (etaleComparison_transport_snd (f' ≫ g) (h ≫ f) h_cart.w.symm W t).trans ht
  have Ht := etaleComparison_comp_chart f' g W (restrictGraphOver g V) a t
    (by simpa only [W, Category.assoc, etaleComparison_graph_snd,
      Category.comp_id] using ht)
  have Hc := etaleComparison_comp_chart h f W b (restrictGraphOver h U) c
    (by
      have hg := etaleComparison_graph_snd h U
      have hg' := congrArg (fun k : ofOver U.left ⟶ ofOver U.left ↦
        k ≫ b.left ≫ etaleBaseChangeSnd f W) hg
      exact (hc.trans hb.symm).trans
        (hg'.trans (Category.id_comp (b.left ≫ etaleBaseChangeSnd f W))).symm)
  let ηg := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
    ((restrictAdjunction g).unit.app ((pushforward f).obj F))
  let ηh := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).map
    ((restrictAdjunction h).unit.app F)
  let T := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
    (eqToHom (congrArg (fun e ↦ (pushforward e).obj R) h_cart.w))
  let Eg := EtaleTopos.extensionEvaluation Y' ((typePushforward f').obj N)
    (restrictGraphOver g V)
  let Ea := EtaleTopos.extensionEvaluation X' N a
  have hbottom := congrArg (fun k ↦
    ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map k).hom.app (op W))
    (pushforwardEtaleBaseChangeHom_unit_bottom h_cart F)
  simp only [Functor.map_comp, etaleComparison_pushforward_map] at hbottom
  change ηg.hom.app (op W) ≫ ((typePushforward g).map B).hom.app (op W) =
    ((typePushforward f).map ηh).hom.app (op W) ≫
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
        ((pushforwardComp h f).hom.app R)).hom.app (op W) ≫
      T.hom.app (op W) ≫
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
        ((pushforwardComp f' g).inv.app R)).hom.app (op W) at hbottom
  rw [etaleComparison_comp_hom, etaleComparison_comp_inv] at hbottom
  have hl : ηg.hom.app (op W) ≫ ((typePushforward g).map B).hom.app (op W) ≫ Eg ≫ Ea =
      B.hom.app (op V) ≫ Ea := by
    have hn := EtaleTopos.extensionEvaluation_naturality Y' B (restrictGraphOver g V)
    change ((typePushforward g).map B).hom.app (op W) ≫ Eg =
      EtaleTopos.extensionEvaluation Y'
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y')).obj
          ((restrictFunctor g).obj ((pushforward f).obj F)))
        (restrictGraphOver g V) ≫ B.hom.app (op V) at hn
    have hu := etaleComparison_unit_graph g ((pushforward f).obj F) V
    have hn' := congrArg (fun z ↦ ηg.hom.app (op W) ≫ z ≫ Ea) hn
    have hu' := congrArg (fun z ↦ z ≫ B.hom.app (op V) ≫ Ea) hu
    exact hn'.trans hu'
  have hi : ((typePushforwardComp f' g).inv.app N).hom.app (op W) ≫ Eg ≫ Ea =
      EtaleTopos.extensionEvaluation X' N t := by
    have hj := typePushforwardComp_evaluation f' g N W (restrictGraphOver g V) a t Ht
    have hj' := congrArg (fun z ↦
      ((typePushforwardComp f' g).inv.app N).hom.app (op W) ≫ z) hj.symm
    have hii := congrArg (fun k ↦ k.hom.app (op W))
      ((typePushforwardComp f' g).inv_hom_id_app N)
    change ((typePushforwardComp f' g).inv.app N).hom.app (op W) ≫
      ((typePushforwardComp f' g).hom.app N).hom.app (op W) = 𝟙 _ at hii
    calc
      _ = ((typePushforwardComp f' g).inv.app N).hom.app (op W) ≫
          (((typePushforwardComp f' g).hom.app N).hom.app (op W) ≫
            EtaleTopos.extensionEvaluation X' N t) := hj'
      _ = _ := by rw [← Category.assoc, hii, Category.id_comp]
  have he := etaleComparison_transport (h ≫ f) (f' ≫ g) h_cart.w R W c
  have hct : c ≫ eqToHom (congrArg (fun e ↦ (etaleBaseChange e).obj W) h_cart.w) = t := by
    dsimp only [c]
    simp
  rw [hct] at he
  have hh := typePushforwardComp_evaluation h f N W b (restrictGraphOver h U) c Hc
  have hn := EtaleTopos.extensionEvaluation_naturality X ηh b
  change ((typePushforward f).map ηh).hom.app (op W) ≫
    EtaleTopos.extensionEvaluation X ((typePushforward h).obj N) b =
    EtaleTopos.extensionEvaluation X Q b ≫ ηh.hom.app (op P) at hn
  have hu := etaleComparison_unit_graph h F U
  exact etaleComparison_chart_calculation hl hbottom hi he hh hn hu

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical adjoint comparison evaluates on the same cartesian chart as the
explicit geometric comparison, with the specified forgetful and restriction transports. -/
theorem pushforwardEtaleBaseChangeNatTrans_hom_evaluation (F : X.Modules)
    (V : smallEtaleSite Y') {U : smallEtaleSite X'}
    (a : (smallEtaleToSpaces X').obj U ⟶ (etaleBaseChange f').obj V) :
    ((Functor.whiskerRight (pushforwardEtaleBaseChangeNatTrans h_cart)
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y'))).app F).hom.app (Opposite.op V) ≫
        ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f')).hom.app
          ((restrictFunctor h).obj F)).hom.app (Opposite.op V) ≫
        EtaleTopos.extensionEvaluation X'
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj
            ((restrictFunctor h).obj F)) a =
      ((restrictFunctorIsoInverseImage g).hom.app ((pushforward f).obj F)).hom.app
          (Opposite.op V) ≫
        ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app F).hom.app
          (Opposite.op ((etaleRestriction g).obj V)) ≫
        EtaleTopos.extensionEvaluation X
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F)
          ((etaleRestriction_comp_inclusion h).hom.app U ≫
            (spacesEtaleRestriction h).map a ≫
            (etaleBaseChangeRestrictionIso h_cart).hom.app V) ≫
        ((restrictFunctorIsoInverseImage h).inv.app F).hom.app (Opposite.op U) := by
  rw [pullbackComparison_forget_hom f', pullbackComparison_forget_hom f,
    etaleComparison_restrict_hom_id, etaleComparison_restrict_inv_id]
  change ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y')).map
    (pushforwardEtaleBaseChangeHom h_cart F)).hom.app (op V) ≫ 𝟙 _ ≫
    EtaleTopos.extensionEvaluation X'
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X')).obj
        ((restrictFunctor h).obj F)) a =
    𝟙 _ ≫ 𝟙 _ ≫ EtaleTopos.extensionEvaluation X
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj F)
      ((etaleRestriction_comp_inclusion h).hom.app U ≫
        (spacesEtaleRestriction h).map a ≫
        (etaleBaseChangeRestrictionIso h_cart).hom.app V) ≫ 𝟙 _
  simpa only [Category.id_comp, Category.comp_id] using etaleComparison_chart h_cart F V a

end CanonicalComparison

/-- The explicit geometric comparison agrees with the adjoint base-change comparison.
This is a compatibility law for specified maps; it supplies no inverse data. -/
theorem pushforwardEtaleBaseChangeUnderlyingIso_hom :
    (pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom =
      Functor.whiskerRight (pushforwardEtaleBaseChangeNatTrans h_cart)
        (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y')) := by
  refine (pushforwardEtaleBaseChangeUnderlyingIso_hom_ext h_cart
    (Functor.whiskerRight (pushforwardEtaleBaseChangeNatTrans h_cart)
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y'))) ?_).symm
  intro F V U a
  exact (pushforwardEtaleBaseChangeNatTrans_hom_evaluation h_cart F V a).trans
    (pushforwardEtaleBaseChangeUnderlyingIso_hom_evaluation h_cart F V a).symm

set_option maxRecDepth 4096 in
/-- Lift the explicit underlying isomorphism using linearity of the canonical comparison. -/
def pushforwardEtaleBaseChangeNatIso :
    pushforward f ⋙ restrictFunctor g ≅ restrictFunctor h ⋙ pushforward f' :=
  Sheaf.InternalModule.functorIsoOfUnderlying (structureSheaf Y')
    (pushforwardEtaleBaseChangeUnderlyingIso h_cart)
    (by
      rw [pushforwardEtaleBaseChangeUnderlyingIso_hom]
      intro F U x y
      exact map_add (((pushforwardEtaleBaseChangeNatTrans h_cart).app F).val.app U).hom x y)
    (by
      rw [pushforwardEtaleBaseChangeUnderlyingIso_hom]
      intro F U r x
      exact map_smul (((pushforwardEtaleBaseChangeNatTrans h_cart).app F).val.app U).hom r x)

set_option maxRecDepth 4096 in
/-- The explicit module isomorphism has the canonical comparison as its forward map. -/
theorem pushforwardEtaleBaseChangeNatIso_hom :
    (pushforwardEtaleBaseChangeNatIso h_cart).hom =
      pushforwardEtaleBaseChangeNatTrans h_cart := by
  ext F U x
  change Sheaf.InternalModule.underlyingApp (structureSheaf Y')
      ((pushforwardEtaleBaseChangeUnderlyingIso h_cart).hom.app F) U x = _
  rw [pushforwardEtaleBaseChangeUnderlyingIso_hom]
  rfl

set_option maxRecDepth 4096 in
/-- The identification `(f_* F)|_{Y'} ≅ f'_*(F|_{X'})` of sheaves of modules on `Y'_étale`.
The inverse is the explicit geometric inverse on sections. -/
def pushforwardEtaleBaseChangeIso (F : X.Modules) :
    (restrictFunctor g).obj ((pushforward f).obj F) ≅
      (pushforward f').obj ((restrictFunctor h).obj F) where
  hom := pushforwardEtaleBaseChangeHom h_cart F
  inv := (pushforwardEtaleBaseChangeNatIso h_cart).inv.app F
  hom_inv_id := by
    rw [pushforwardEtaleBaseChangeHom_eq, ← pushforwardEtaleBaseChangeNatIso_hom]
    exact (pushforwardEtaleBaseChangeNatIso h_cart).hom_inv_id_app F
  inv_hom_id := by
    rw [pushforwardEtaleBaseChangeHom_eq, ← pushforwardEtaleBaseChangeNatIso_hom]
    exact (pushforwardEtaleBaseChangeNatIso h_cart).inv_hom_id_app F

set_option maxRecDepth 4096 in
/-- On sections the inverse retains the inverse function of the geometric underlying
isomorphism. Compatibility proofs only supply the linearity laws. -/
theorem pushforwardEtaleBaseChangeIso_inv_app (F : X.Modules)
    (U : (smallEtaleSite Y')ᵒᵖ)
    (x : ((pushforward f').obj ((restrictFunctor h).obj F)).val.obj U) :
    ((pushforwardEtaleBaseChangeIso h_cart F).inv.val.app U).hom x =
      Sheaf.InternalModule.underlyingApp (structureSheaf Y')
        ((pushforwardEtaleBaseChangeUnderlyingIso h_cart).inv.app F) U x :=
  rfl

set_option maxRecDepth 4096 in
/-- The comparison is invertible because its inverse has been constructed. -/
instance isIso_pushforwardEtaleBaseChangeHom (F : X.Modules) :
    IsIso (pushforwardEtaleBaseChangeHom h_cart F) :=
  (pushforwardEtaleBaseChangeIso h_cart F).isIso_hom

/-- The forward map of the module base-change isomorphism is the comparison morphism. -/
theorem pushforwardEtaleBaseChangeIso_hom (F : X.Modules) :
    (pushforwardEtaleBaseChangeIso h_cart F).hom =
      pushforwardEtaleBaseChangeHom h_cart F :=
  rfl

end Cartesian

end AlgebraicGeometry.AlgebraicSpace.Modules
