module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.OverField
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped FintypeCatDiscrete

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- The geometric-to-arithmetic fundamental-group homomorphism is injective. -/
theorem geometricToArithmetic_injective {k : Type u} [Field k] (X : SchemeOverField k)
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [ConnectedSpace (geometricBaseChange X)]
    (xbar : GeometricPoint (geometricBaseChange X)) :
    Function.Injective (geometricToArithmetic X xbar) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- A connected finite étale object has preconnected underlying scheme. -/
theorem preconnectedSpace_of_isConnected_finiteEtale {B : Scheme.{u}} (V : FiniteEtale B)
    [IsConnected V] : PreconnectedSpace V.left := by
  classical
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  by_cases hnonempty : s.Nonempty
  · right
    let U : V.left.Opens := ⟨s, hs.isOpen⟩
    letI : IsClosedImmersion U.ι := by
      apply IsClosedImmersion.of_isPreimmersion
      simpa only [Scheme.Opens.range_ι] using (show IsClosed (U : Set V.left) from hs.isClosed)
    let W : FiniteEtale B :=
      { toComma := Over.mk (U.ι ≫ V.hom)
        prop := finiteEtaleMorphism.comp_mem _ _ ⟨inferInstance, inferInstance⟩ V.prop }
    let i : W ⟶ V := MorphismProperty.Over.homMk U.ι (by rfl)
    letI : Mono i := ⟨fun g h eq ↦ by
      apply MorphismProperty.Over.Hom.ext
      exact (cancel_mono U.ι).1 (congrArg (fun k ↦ k.left) eq)⟩
    letI : IsIso i := IsConnected.noTrivialComponent W i (by
      intro h
      let E : FiniteEtale B :=
        { toComma := Over.mk (Scheme.emptyTo B)
          prop := by
            constructor
            · change IsFinite (Scheme.emptyTo B)
              infer_instance
            · change Etale (Scheme.emptyTo B)
              infer_instance }
      obtain ⟨v, hv⟩ := hnonempty
      exact PEmpty.elim ((h.to E).left ⟨v, hv⟩))
    apply Set.eq_univ_of_forall
    intro v
    have hv : U.ι ((inv i).left v) = v :=
      congrArg (fun k : V.left ⟶ V.left ↦ k v)
        (congrArg (fun k ↦ k.left) (IsIso.inv_hom_id i))
    exact hv ▸ ((inv i).left v).property
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hnonempty

set_option backward.isDefEq.respectTransparency false in
/-- The connected algebraic-closure base change forces preconnectedness after
pullback to any preconnected finite étale cover of the ground field (Stacks 0BTX). -/
theorem arithmeticBaseChange_preconnectedSpace {k : Type u} [Field k] (X : SchemeOverField k)
    [ConnectedSpace (geometricBaseChange X)]
    (V : FiniteEtale (Spec (CommRingCat.of k))) [PreconnectedSpace V.left] :
    PreconnectedSpace ((finiteEtaleBaseChange X.hom).obj V).left := by
  classical
  letI : PreconnectedSpace
      (CategoryTheory.Limits.pullback (C := Scheme) X.hom V.hom) := by
    cases isEmpty_or_nonempty V.left with
    | inl hempty =>
      letI : IsEmpty (CategoryTheory.Limits.pullback (C := Scheme) X.hom V.hom) :=
        ⟨fun p ↦ hempty.false (CategoryTheory.Limits.pullback.snd X.hom V.hom p)⟩
      infer_instance
    | inr hnonempty =>
      letI : IsFinite V.hom := V.prop.1
      letI : IsLocallyArtinian
          ((Functor.fromPUnit (Spec (CommRingCat.of k))).obj V.right) := by
        change IsLocallyArtinian (Spec (CommRingCat.of k))
        infer_instance
      letI : IsLocallyArtinian V.left := IsLocallyArtinian.of_locallyQuasiFinite V.hom
      letI : Subsingleton V.left := subsingleton_of_preconnected_totallyDisconnected
      obtain ⟨v⟩ := hnonempty
      let K := V.left.residueField v
      let a : Spec (CommRingCat.of K) ⟶ V.left := V.left.fromSpecResidueField v
      letI : IsClosedImmersion a :=
        isClosed_singleton_iff_isClosedImmersion.mp (isClosed_discrete {v})
      let φ : CommRingCat.of k ⟶ CommRingCat.of K := Spec.preimage (a ≫ V.hom)
      have hφ : Spec.map φ = a ≫ V.hom := Spec.map_preimage _
      letI : Algebra k K := φ.hom.toAlgebra
      have hq : φ.hom.QuasiFinite := by
        apply (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mp
        rw [hφ]
        infer_instance
      letI : Algebra.QuasiFinite k K := hq
      letI : Module.Finite k K := Module.Finite.of_quasiFinite
      let ι : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
      let g : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ V.left :=
        Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ a
      have hg : g ≫ V.hom = FieldExtension.specMap k (AlgebraicClosure k) := by
        dsimp only [g]
        rw [Category.assoc, ← hφ, ← Spec.map_comp]
        congr 1
        exact CommRingCat.hom_ext (RingHom.ext ι.commutes)
      letI : Surjective g := inferInstance
      let e :
          CategoryTheory.Limits.pullback (C := Scheme)
              (CategoryTheory.Limits.pullback.snd X.hom V.hom) g ≅
            geometricBaseChange X :=
        CategoryTheory.Limits.pullbackLeftPullbackSndIso X.hom V.hom g ≪≫
          CategoryTheory.Limits.pullback.congrHom rfl hg
      letI : ConnectedSpace
          (CategoryTheory.Limits.pullback (C := Scheme)
            (CategoryTheory.Limits.pullback.snd X.hom V.hom) g) :=
        e.hom.homeomorph.connectedSpace_iff.mpr inferInstance
      exact ((CategoryTheory.Limits.pullback.fst
        (CategoryTheory.Limits.pullback.snd X.hom V.hom) g).surjective.connectedSpace
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.Limits.pullback.snd X.hom V.hom) g).continuous).toPreconnectedSpace
  exact (CategoryTheory.Limits.pullbackSymmetry X.hom V.hom).hom.surjective.denseRange.preconnectedSpace
    (CategoryTheory.Limits.pullbackSymmetry X.hom V.hom).hom.continuous

set_option backward.isDefEq.respectTransparency false in
/-- Geometric connectedness gives categorical connectedness. The inverse of a
nonempty monomorphism is the actual open-immersion lift of the identity. -/
theorem isConnected_finiteEtale_of_connectedSpace {B : Scheme.{u}} (V : FiniteEtale B)
    [ConnectedSpace V.left] : IsConnected V where
  notInitial h := by
    let E : FiniteEtale B :=
      { toComma := Over.mk (Scheme.emptyTo B)
        prop := by
          constructor
          · change IsFinite (Scheme.emptyTo B)
            infer_instance
          · change Etale (Scheme.emptyTo B)
            infer_instance }
    obtain ⟨v⟩ := (inferInstance : Nonempty V.left)
    exact PEmpty.elim ((h.to E).left v)
  noTrivialComponent W i mono hW := by
    classical
    letI : Mono i := mono
    have hnonempty : Nonempty W.left := by
      by_contra hempty
      letI : IsEmpty W.left := not_nonempty_iff.mp hempty
      apply hW
      exact CategoryTheory.Limits.IsInitial.ofUniqueHom
        (fun T ↦ MorphismProperty.Over.homMk
          ((AlgebraicGeometry.isInitialOfIsEmpty (X := W.left)).to T.left) (by
            exact (AlgebraicGeometry.isInitialOfIsEmpty (X := W.left)).hom_ext _ _))
        (by
          intro T f
          apply MorphismProperty.Over.Hom.ext
          exact (AlgebraicGeometry.isInitialOfIsEmpty (X := W.left)).hom_ext _ _)
    letI : IsOpenImmersion i.left := FiniteEtale.mono_isOpenImmersion i
    have hcover : Set.range i.left = Set.univ :=
      IsClopen.eq_univ
        ⟨FiniteEtale.mono_isClosed_range i, i.left.isOpenEmbedding.isOpen_range⟩
        (Set.range_nonempty_iff_nonempty.mpr hnonempty)
    let reverse : V ⟶ W := MorphismProperty.Over.homMk
      (IsOpenImmersion.lift i.left (𝟙 V.left) (by rw [hcover]; exact Set.subset_univ _))
      (by
        rw [← MorphismProperty.Over.w i, ← Category.assoc,
          IsOpenImmersion.lift_fac, Category.id_comp])
    have hreverse : reverse ≫ i = 𝟙 V := by
      apply MorphismProperty.Over.Hom.ext
      exact IsOpenImmersion.lift_fac _ _ _
    exact ⟨⟨reverse, by
      apply (cancel_mono i).1
      simp only [Category.assoc, hreverse, Category.comp_id, Category.id_comp], hreverse⟩⟩

/-- Pullback along the structure map preserves connected finite étale objects,
with the inverse-bearing categorical field supplied by the native open lift. -/
theorem arithmeticBaseChange_isConnected {k : Type u} [Field k] (X : SchemeOverField k)
    [ConnectedSpace (geometricBaseChange X)]
    (V : FiniteEtale (Spec (CommRingCat.of k))) [IsConnected V]
    (v : ((finiteEtaleBaseChange X.hom).obj V).left) :
    IsConnected ((finiteEtaleBaseChange X.hom).obj V) := by
  letI : PreconnectedSpace V.left := preconnectedSpace_of_isConnected_finiteEtale V
  letI : ConnectedSpace ((finiteEtaleBaseChange X.hom).obj V).left :=
    { toPreconnectedSpace := arithmeticBaseChange_preconnectedSpace X V
      toNonempty := ⟨v⟩ }
  exact isConnected_finiteEtale_of_connectedSpace _

/-- The arithmetic-to-Galois fundamental-group homomorphism is surjective.
The lift witness comes from the native compactness construction for fiber
functor automorphisms, applied to the genuine base-change functor. -/
theorem arithmeticToGalois_surjective {k : Type u} [Field k] (X : SchemeOverField k)
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [ConnectedSpace (geometricBaseChange X)] (ybar : GeometricPoint X.left) :
    Function.Surjective (arithmeticToGalois X ybar) := by
  letI : ConnectedSpace X.left :=
    { toPreconnectedSpace := (connectedSpace_of_geometricBaseChange X).toPreconnectedSpace
      toNonempty := ⟨ybar.hom default⟩ }
  let F := GeometricPoint.finiteFiber (galoisPoint X ybar)
  let F' := GeometricPoint.finiteFiber ybar
  let H := finiteEtaleBaseChange X.hom
  let t : H ⋙ F' ≅ F := GeometricPoint.finiteFiberBaseChangeIso X.hom ybar
  let h : Aut F' →ₜ* Aut F := GeometricPoint.fundamentalGroupMap X.hom ybar
  -- The action is restriction along the actual induced homomorphism.
  letI action (V : FiniteEtale (Spec (CommRingCat.of k))) :
      MulAction (Aut F') (F.obj V) := by
    letI : MulAction (Aut F) (F.obj V) := inferInstanceAs
      (MulAction (Aut (GeometricPoint.finiteFiber (galoisPoint X ybar)))
        ((GeometricPoint.finiteFiber (galoisPoint X ybar)).obj V))
    exact MulAction.compHom _ h.toMonoidHom
  letI naturalAction : IsNaturalSMul F (Aut F') :=
    { naturality := fun g V W f x ↦ by
        change F.map f ((h g).hom.app V x) = (h g).hom.app W (F.map f x)
        exact (ConcreteCategory.congr_hom ((h g).hom.naturality f) x).symm }
  letI continuousAction (V : FiniteEtale (Spec (CommRingCat.of k))) :
      ContinuousSMul (Aut F') (F.obj V) :=
    MulAction.continuousSMul_compHom (X := F.obj V) h.continuous
  have transitive (V : FiniteEtale (Spec (CommRingCat.of k))) [IsGalois V] :
      MulAction.IsPretransitive (Aut F') (F.obj V) := by
    refine ⟨fun x y ↦ ?_⟩
    let x' : F'.obj (H.obj V) := t.inv.app V x
    letI : IsConnected (H.obj V) :=
      arithmeticBaseChange_isConnected X V (x'.left (default : Spec (CommRingCat.of ybar.K)))
    let y' : F'.obj (H.obj V) := t.inv.app V y
    letI : MulAction (Aut F') (F'.obj (H.obj V)) := inferInstanceAs
      (MulAction (Aut ybar.finiteFiber) (ybar.finiteFiber.obj (H.obj V)))
    letI : MulAction.IsPretransitive (Aut F') (F'.obj (H.obj V)) :=
      FiberFunctor.isPretransitive_of_isConnected F' (H.obj V)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Aut F') x' y'
    refine ⟨g, ?_⟩
    change t.hom.app V (g.hom.app (H.obj V) (t.inv.app V x)) = y
    change g.hom.app (H.obj V) (t.inv.app V x) = t.inv.app V y at hg
    exact (congrArg (fun z ↦ t.hom.app V z) hg).trans
      (FintypeCat.inv_hom_id_apply (t.app V) y)
  have native := toAut_surjective_of_isPretransitive F (Aut F') transitive
  have comparison : toAut F (Aut F') = h.toMonoidHom := by
    ext g V x
    rfl
  rw [comparison] at native
  exact native

/-- The image of the geometric fundamental group is the kernel of the arithmetic-to-Galois map. -/
theorem geometricToArithmetic_range_eq_arithmeticToGalois_ker
    {k : Type u} [Field k] (X : SchemeOverField k)
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [ConnectedSpace (geometricBaseChange X)]
    (xbar : GeometricPoint (geometricBaseChange X)) :
    MonoidHom.range (geometricToArithmetic X xbar).hom.toMonoidHom =
      MonoidHom.ker (arithmeticToGalois X (arithmeticPoint X xbar)).hom.toMonoidHom :=
  sorry

/-- The geometric-arithmetic sequence of fundamental groups is short exact. -/
theorem geometricArithmetic_shortExact
    {k : Type u} [Field k] (X : SchemeOverField k)
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [ConnectedSpace (geometricBaseChange X)]
    (xbar : GeometricPoint (geometricBaseChange X)) :
    Function.Injective (geometricToArithmetic X xbar) ∧
      MonoidHom.range (geometricToArithmetic X xbar).hom.toMonoidHom =
        MonoidHom.ker (arithmeticToGalois X (arithmeticPoint X xbar)).hom.toMonoidHom ∧
      Function.Surjective (arithmeticToGalois X (arithmeticPoint X xbar)) := sorry

end AlgebraicGeometry.SchemeOverField
