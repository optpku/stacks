module

public import ReasLib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Cohomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.ShortExactClassification

/-!
# The extension class of a continuous one-cocycle

The comparison sends `c` to the extension with middle term `M × R` and action
`g (m,a) = (g m + a c(g), a)`. Thus the forward comparison is specified before
any invertibility assertion. The inverse below is the unique inverse of this map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Abelian

universe u

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat.ContinuousH1

variable {R G : Type u} [CommRing R] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- The explicit upper triangular action attached to a continuous cocycle. -/
def extensionAction (M : DiscreteModuleCat R G) (c : cocycles M) :
    Action (ModuleCat R) G where
  V := ModuleCat.of R (M.obj.V × R)
  ρ :=
    { toFun := fun g ↦ ModuleCat.ofHom
        { toFun := fun x ↦ ((M.obj.ρ g).hom x.1 + x.2 • c.val g, x.2)
          map_add' := by
            intro x y
            apply Prod.ext
            · simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
              abel
            · rfl
          map_smul' := by
            intro a x
            apply Prod.ext
            · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_smul]
              simp only [smul_eq_mul, RingHom.id_apply]
            · rfl }
      map_one' := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Prod.ext
        · change (M.obj.ρ 1).hom x.1 + x.2 • c.val 1 = x.1
          rw [cocycle_one M c]
          simp
        · rfl
      map_mul' := by
        intro g h
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Prod.ext
        · change (M.obj.ρ (g * h)).hom x.1 + x.2 • c.val (g * h) =
            (M.obj.ρ g).hom ((M.obj.ρ h).hom x.1 + x.2 • c.val h) + x.2 • c.val g
          rw [c.property g h, M.obj.ρ.map_mul]
          simp only [End.mul_def, ModuleCat.hom_comp, LinearMap.comp_apply, map_add, map_smul, smul_add]
          abel
        · rfl }

/-- The extension is again discrete continuous. -/
theorem extensionAction_openStabilizer (M : DiscreteModuleCat R G) (c : cocycles M) :
    openStabilizer R G (extensionAction M c) := by
  intro x
  have h : IsLocallyConstant
      (fun g : G ↦ ((M.obj.ρ g).hom x.1 + x.2 • c.val g, x.2)) :=
    ((orbit_locallyConstant M x.1).add
      (c.val.isLocallyConstant.comp (fun m ↦ x.2 • m))).prodMk
        (IsLocallyConstant.const x.2)
  exact h.isOpen_fiber x

/-- The discrete continuous module `M × R` with cocycle action. -/
def extensionModule (M : DiscreteModuleCat R G) (c : cocycles M) : DiscreteModuleCat R G :=
  ⟨extensionAction M c, extensionAction_openStabilizer M c⟩

/-- Inclusion of the original coefficient in its cocycle extension. -/
def extensionIncl (M : DiscreteModuleCat R G) (c : cocycles M) :
    M ⟶ extensionModule M c :=
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom (LinearMap.inl R M.obj.V R)
      comm := by
        intro g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        change ((M.obj.ρ g).hom m, 0) =
          ((M.obj.ρ g).hom m + (0 : R) • c.val g, 0)
        simp }

/-- Projection of a cocycle extension to the trivial regular coefficient. -/
def extensionProj (M : DiscreteModuleCat R G) (c : cocycles M) :
    extensionModule M c ⟶ trivialCoefficient R G :=
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom (LinearMap.snd R M.obj.V R)
      comm := by
        intro g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }

/-- The short complex of the cocycle extension. -/
def extensionComplex (M : DiscreteModuleCat R G) (c : cocycles M) :
    ShortComplex (DiscreteModuleCat R G) :=
  ShortComplex.mk (extensionIncl M c) (extensionProj M c) (by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    rfl)

/-- The cocycle extension is short exact. -/
theorem extension_shortExact (M : DiscreteModuleCat R G) (c : cocycles M) :
    (extensionComplex M c).ShortExact := by
  let I := (openStabilizer R G).ι
  let U := Action.forget (ModuleCat R) G
  let F := I ⋙ U
  letI : I.PreservesHomology :=
    { preservesKernels := (openStabilizer R G).preservesKernels_ι
      preservesCokernels := (openStabilizer R G).preservesCokernels_ι }
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply ((extensionComplex M c).exact_map_iff_of_faithful I).mp
    apply (((extensionComplex M c).map I).exact_map_iff_of_faithful U).mp
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    refine ⟨x.1, ?_⟩
    apply Prod.ext
    · rfl
    · exact hx.symm
  · apply F.mono_of_mono_map
    apply (ModuleCat.mono_iff_injective _).mpr
    intro m n h
    exact congrArg _root_.Prod.fst h
  · apply F.epi_of_epi_map
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro a
    exact ⟨(0, a), rfl⟩

/-- The derived-invariants class of the explicitly constructed cocycle extension. -/
def extensionClass (M : DiscreteModuleCat R G) (c : cocycles M) :
    cohomologyObject R G 1 M :=
  (extension_shortExact M c).extClass

/-- Push a continuous cocycle forward along a morphism of coefficients. -/
def mapCocycles {M N : DiscreteModuleCat R G} (f : M ⟶ N) :
    cocycles M →ₗ[R] cocycles N where
  toFun c := ⟨⟨fun g ↦ f.hom.hom.hom (c.val g),
    c.val.isLocallyConstant.comp f.hom.hom.hom⟩, by
      intro g h
      change f.hom.hom.hom (c.val (g * h)) = _
      rw [c.property g h, map_add]
      congr 1
      exact ConcreteCategory.congr_hom (f.hom.comm g) (c.val h)⟩
  map_add' c d := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro g
    exact map_add f.hom.hom.hom _ _
  map_smul' a c := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro g
    exact map_smul f.hom.hom.hom a _

@[simp] theorem mapCocycles_id (M : DiscreteModuleCat R G) (c : cocycles M) :
    mapCocycles (𝟙 M) c = c := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro g
  rfl

@[simp] theorem mapCocycles_comp {M N P : DiscreteModuleCat R G}
    (f : M ⟶ N) (h : N ⟶ P) (c : cocycles M) :
    mapCocycles (f ≫ h) c = mapCocycles h (mapCocycles f c) := rfl

@[simp] theorem mapCocycles_add {M N : DiscreteModuleCat R G}
    (f h : M ⟶ N) (c : cocycles M) :
    mapCocycles (f + h) c = mapCocycles f c + mapCocycles h c := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro g
  rfl

@[simp] theorem mapCocycles_zero {M N : DiscreteModuleCat R G} (c : cocycles M) :
    mapCocycles (0 : M ⟶ N) c = 0 := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro g
  rfl

/-- The explicit map of triangular extensions is `(m,a) ↦ (f m,a)`;
its quotient component is the identity. -/
def extensionMap {M N : DiscreteModuleCat R G} (f : M ⟶ N) (c : cocycles M) :
    extensionModule M c ⟶ extensionModule N (mapCocycles f c) :=
  ObjectProperty.homMk
    { hom := ModuleCat.ofHom (f.hom.hom.hom.prodMap (LinearMap.id : R →ₗ[R] R))
      comm := by
        intro g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Prod.ext
        · change f.hom.hom.hom ((M.obj.ρ g).hom x.1 + x.2 • c.val g) =
            (N.obj.ρ g).hom (f.hom.hom.hom x.1) + x.2 • f.hom.hom.hom (c.val g)
          rw [map_add, map_smul]
          congr 1
          exact ConcreteCategory.congr_hom (f.hom.comm g) x.1
        · rfl }

/-- Naturality follows from the fixed quotient endpoint diagram of explicit extensions. -/
theorem extensionClass_naturality {M N : DiscreteModuleCat R G}
    (f : M ⟶ N) (c : cocycles M) :
    extensionClass N (mapCocycles f c) =
      (extensionClass M c).comp (Ext.mk₀ f) (add_zero 1) := by
  let φ : extensionComplex M c ⟶ extensionComplex N (mapCocycles f c) :=
    { τ₁ := f
      τ₂ := extensionMap f c
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        rfl
      comm₂₃ := by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl }
  have h := ShortComplex.ShortExact.extClass_naturality
    (extension_shortExact M c) (extension_shortExact N (mapCocycles f c)) φ
  change (extensionClass M c).comp (Ext.mk₀ f) (add_zero 1) =
    (Ext.mk₀ (𝟙 _)).comp (extensionClass N (mapCocycles f c)) (zero_add 1) at h
  rw [Ext.mk₀_id_comp] at h
  exact h.symm

/-- Addition of cocycles corresponds to Baer addition, using the two projections
and the sum of projections of the biproduct coefficient. -/
theorem extensionClass_add (M : DiscreteModuleCat R G) (c d : cocycles M) :
    extensionClass M (c + d) = extensionClass M c + extensionClass M d := by
  let b : cocycles (M ⊞ M) :=
    mapCocycles biprod.inl c + mapCocycles biprod.inr d
  have h₁ : mapCocycles biprod.fst b = c := by
    simp [b, ← mapCocycles_comp]
  have h₂ : mapCocycles biprod.snd b = d := by
    simp [b, ← mapCocycles_comp]
  rw [← h₁, ← h₂, ← mapCocycles_add, extensionClass_naturality,
    Ext.mk₀_add, Ext.comp_add, ← extensionClass_naturality, ← extensionClass_naturality]
  rfl

/-- Scalar multiplication uses `(m,t) ↦ (a • m,t)` on the middle term. -/
theorem extensionClass_smul (M : DiscreteModuleCat R G) (a : R) (c : cocycles M) :
    extensionClass M (a • c) = a • extensionClass M c := by
  have h : mapCocycles (a • 𝟙 M) c = a • c := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro g
    rfl
  rw [← h, extensionClass_naturality, ← Ext.smul_eq_comp_mk₀]
  rfl

/-- Addition and scalar multiplication of cocycles induce Baer addition and scalar
multiplication of their extension classes. -/
theorem extensionClass_isLinearMap (M : DiscreteModuleCat R G) :
    IsLinearMap R (extensionClass M) :=
  ⟨extensionClass_add M, extensionClass_smul M⟩

set_option backward.isDefEq.respectTransparency false in
/-- A coboundary gives a split extension. -/
theorem extensionClass_coboundary (M : DiscreteModuleCat R G) (m : M.obj.V) :
    extensionClass M (coboundary M m) = 0 := by
  let s : trivialCoefficient R G ⟶ extensionModule M (coboundary M m) :=
    ObjectProperty.homMk
      { hom := ModuleCat.ofHom
          { toFun := fun a ↦ (a • (-m), a)
            map_add' := by intro a b; simp [add_smul, add_comm]
            map_smul' := by intro a b; simp [mul_smul] }
        comm := by
          intro g
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          change R at a
          change (a • (-m), a) =
            ((M.obj.ρ g).hom (a • (-m)) +
              a • ((M.obj.ρ g).hom m - m), a)
          apply Prod.ext
          · simp only [map_smul, map_neg, smul_sub, smul_neg]
            abel
          · rfl }
  have hs : s ≫ extensionProj M (coboundary M m) = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  have h := congrArg
    (fun z : Ext (extensionModule M (coboundary M m)) M 1 ↦
      (Ext.mk₀ s).comp z (zero_add 1))
    (extension_shortExact M (coboundary M m)).comp_extClass
  change (Ext.mk₀ s).comp
    ((Ext.mk₀ (extensionProj M (coboundary M m))).comp
      (extensionClass M (coboundary M m)) (zero_add 1)) (zero_add 1) =
        (Ext.mk₀ s).comp 0 (zero_add 1) at h
  rw [Ext.mk₀_comp_mk₀_assoc, hs, Ext.mk₀_id_comp, Ext.comp_zero] at h
  exact h

/-- The canonical comparison from cocycles modulo coboundaries to derived invariants. -/
def comparison (M : DiscreteModuleCat R G) :
    ModuleCat.of R (Quotient M) ⟶ cohomologyObject R G 1 M :=
  ModuleCat.ofHom ((coboundaries M).liftQ
    (IsLinearMap.mk' _ (extensionClass_isLinearMap M)) (by
      rintro c ⟨m, rfl⟩
      exact extensionClass_coboundary M m))

/-- The comparison sends a cocycle class to its specified extension class. -/
theorem comparison_classMap (M : DiscreteModuleCat R G) (c : cocycles M) :
    comparison M (classMap M c) = extensionClass M c := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Changing the lift by `i m` changes its cocycle by exactly the coboundary of `m`. -/
theorem coboundary_eq_sub_of_lifts {M E : DiscreteModuleCat R G} (i : M ⟶ E)
    (hi : Function.Injective i.hom.hom.hom) (c d : cocycles M)
    (e e' : E.obj.V) (m : M.obj.V) (hm : e' = e + i.hom.hom.hom m)
    (hc : ∀ g, i.hom.hom.hom (c.val g) = (E.obj.ρ g).hom e - e)
    (hd : ∀ g, i.hom.hom.hom (d.val g) = (E.obj.ρ g).hom e' - e') :
    coboundary M m = d - c := by
  apply Subtype.ext
  apply LocallyConstant.ext
  intro g
  apply hi
  change i.hom.hom.hom ((M.obj.ρ g).hom m - m) =
    i.hom.hom.hom (d.val g - c.val g)
  have hii : i.hom.hom.hom ((M.obj.ρ g).hom m) =
      (E.obj.ρ g).hom (i.hom.hom.hom m) :=
    ConcreteCategory.congr_hom (i.hom.comm g) m
  rw [map_sub, map_sub, hc, hd, hm, map_add, hii]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- A short exact sequence ending in the trivial regular coefficient has the
class of an explicit continuous cocycle extension. All lifts are eliminated in Prop. -/
theorem exists_cocycle_of_shortExact (M E : DiscreteModuleCat R G)
    (i : M ⟶ E) (p : E ⟶ trivialCoefficient R G) (z : i ≫ p = 0)
    (hS : (ShortComplex.mk i p z).ShortExact) :
    ∃ c : cocycles M, extensionClass M c = hS.extClass := by
  classical
  let I := (openStabilizer R G).ι
  let U := Action.forget (ModuleCat R) G
  let F := I ⋙ U
  letI : I.PreservesHomology :=
    { preservesKernels := (openStabilizer R G).preservesKernels_ι
      preservesCokernels := (openStabilizer R G).preservesCokernels_ι }
  haveI : Mono i := hS.mono_f
  haveI : Epi p := hS.epi_g
  have hi : Function.Injective i.hom.hom.hom :=
    (ModuleCat.mono_iff_injective (F.map i)).mp inferInstance
  have hp : Function.Surjective p.hom.hom.hom :=
    (ModuleCat.epi_iff_surjective (F.map p)).mp inferInstance
  have hex : ∀ x : E.obj.V, p.hom.hom.hom x = 0 →
      ∃ m : M.obj.V, i.hom.hom.hom m = x :=
    (ShortComplex.moduleCat_exact_iff _).mp ((hS.exact.map I).map U)
  change Function.Surjective (p.hom.hom.hom : E.obj.V → R) at hp
  obtain ⟨e, he⟩ := hp (1 : R)
  have hpi (g : G) (x : E.obj.V) :
      p.hom.hom.hom ((E.obj.ρ g).hom x) = p.hom.hom.hom x :=
    ConcreteCategory.congr_hom (p.hom.comm g) x
  have hii (g : G) (m : M.obj.V) :
      i.hom.hom.hom ((M.obj.ρ g).hom m) = (E.obj.ρ g).hom (i.hom.hom.hom m) :=
    ConcreteCategory.congr_hom (i.hom.comm g) m
  let s : E.obj.V → M.obj.V := Function.invFun i.hom.hom.hom
  have hs (m : M.obj.V) : s (i.hom.hom.hom m) = m := Function.leftInverse_invFun hi m
  have his (x : E.obj.V) (hx : p.hom.hom.hom x = 0) : i.hom.hom.hom (s x) = x := by
    obtain ⟨m, rfl⟩ := hex x hx
    rw [hs]
  have hpge (g : G) : p.hom.hom.hom ((E.obj.ρ g).hom e - e) = 0 := by
    rw [map_sub, hpi]
    change p.hom.hom.hom e - p.hom.hom.hom e = 0
    exact sub_self _
  let c : cocycles M :=
    ⟨⟨fun g ↦ s ((E.obj.ρ g).hom e - e),
      ((orbit_locallyConstant E e).sub (IsLocallyConstant.const e)).comp s⟩, by
        intro g h
        apply hi
        change i.hom.hom.hom (s ((E.obj.ρ (g * h)).hom e - e)) =
          i.hom.hom.hom (s ((E.obj.ρ g).hom e - e) +
            (M.obj.ρ g).hom (s ((E.obj.ρ h).hom e - e)))
        rw [his _ (hpge (g * h)), map_add,
          hii, his _ (hpge g), his _ (hpge h)]
        rw [map_sub, E.obj.ρ.map_mul]
        change (E.obj.ρ g).hom ((E.obj.ρ h).hom e) - e =
          (E.obj.ρ g).hom e - e +
            ((E.obj.ρ g).hom ((E.obj.ρ h).hom e) - (E.obj.ρ g).hom e)
        abel⟩
  have hc (g : G) : i.hom.hom.hom (c.val g) = (E.obj.ρ g).hom e - e := his _ (hpge g)
  let t : extensionModule M c ⟶ E := ObjectProperty.homMk
    { hom := ModuleCat.ofHom
        { toFun := fun x ↦ i.hom.hom.hom x.1 + x.2 • e
          map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
          map_smul' := by intro a x; simp [smul_add, mul_smul] }
      comm := by
        intro g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change i.hom.hom.hom ((M.obj.ρ g).hom x.1 + x.2 • c.val g) + x.2 • e =
          (E.obj.ρ g).hom (i.hom.hom.hom x.1 + x.2 • e)
        rw [map_add, map_smul, hc, hii,
          map_add, map_smul, smul_sub]
        abel }
  have hz (m : M.obj.V) : p.hom.hom.hom (i.hom.hom.hom m) = 0 := by
    exact ConcreteCategory.congr_hom (congrArg (fun f ↦ F.map f) z) m
  let φ : extensionComplex M c ⟶ ShortComplex.mk i p z :=
    { τ₁ := 𝟙 M
      τ₂ := t
      τ₃ := 𝟙 _
      comm₁₂ := by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        change i.hom.hom.hom m = i.hom.hom.hom m + (0 : R) • e
        simp
      comm₂₃ := by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change p.hom.hom.hom (i.hom.hom.hom x.1 + x.2 • e) = x.2
        rw [map_add, map_smul, hz, he]
        simp }
  refine ⟨c, ?_⟩
  have h := ShortComplex.ShortExact.extClass_naturality (extension_shortExact M c) hS φ
  change (extensionClass M c).comp (Ext.mk₀ (𝟙 M)) (add_zero 1) =
    (Ext.mk₀ (𝟙 (trivialCoefficient R G))).comp hS.extClass (zero_add 1) at h
  rw [Ext.comp_mk₀_id, Ext.mk₀_id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The connecting class of an invariant quotient vector is represented by the
continuous cocycle measuring the action difference of a lift. Both the lift and
the cocycle are retained in the conclusion, so this also controls its sign. -/
theorem exists_cocycle_of_invariant_lift (M E N : DiscreteModuleCat R G)
    (i : M ⟶ E) (p : E ⟶ N) (z : i ≫ p = 0)
    (hS : (ShortComplex.mk i p z).ShortExact)
    (v : trivialCoefficient R G ⟶ N) :
    ∃ (c : cocycles M) (e : E.obj.V),
      p.hom.hom.hom e = v.hom.hom.hom (1 : R) ∧
      (∀ g, i.hom.hom.hom (c.val g) = (E.obj.ρ g).hom e - e) ∧
      extensionClass M c = (Ext.mk₀ v).comp hS.extClass (zero_add 1) := by
  classical
  let I := (openStabilizer R G).ι
  let U := Action.forget (ModuleCat R) G
  let F := I ⋙ U
  letI : I.PreservesHomology :=
    { preservesKernels := (openStabilizer R G).preservesKernels_ι
      preservesCokernels := (openStabilizer R G).preservesCokernels_ι }
  haveI : Mono i := hS.mono_f
  haveI : Epi p := hS.epi_g
  have hi : Function.Injective i.hom.hom.hom :=
    (ModuleCat.mono_iff_injective (F.map i)).mp inferInstance
  have hp : Function.Surjective p.hom.hom.hom :=
    (ModuleCat.epi_iff_surjective (F.map p)).mp inferInstance
  have hex : ∀ x : E.obj.V, p.hom.hom.hom x = 0 →
      ∃ m : M.obj.V, i.hom.hom.hom m = x :=
    (ShortComplex.moduleCat_exact_iff _).mp ((hS.exact.map I).map U)
  obtain ⟨e, he⟩ := hp (v.hom.hom.hom (1 : R))
  have hpi (g : G) (x : E.obj.V) :
      p.hom.hom.hom ((E.obj.ρ g).hom x) = (N.obj.ρ g).hom (p.hom.hom.hom x) :=
    ConcreteCategory.congr_hom (p.hom.comm g) x
  have hii (g : G) (m : M.obj.V) :
      i.hom.hom.hom ((M.obj.ρ g).hom m) = (E.obj.ρ g).hom (i.hom.hom.hom m) :=
    ConcreteCategory.congr_hom (i.hom.comm g) m
  let s : E.obj.V → M.obj.V := Function.invFun i.hom.hom.hom
  have hs (m : M.obj.V) : s (i.hom.hom.hom m) = m := Function.leftInverse_invFun hi m
  have his (x : E.obj.V) (hx : p.hom.hom.hom x = 0) : i.hom.hom.hom (s x) = x := by
    obtain ⟨m, rfl⟩ := hex x hx
    rw [hs]
  have hpge (g : G) : p.hom.hom.hom ((E.obj.ρ g).hom e - e) = 0 := by
    rw [map_sub, hpi]
    rw [he]
    have hv := ConcreteCategory.congr_hom (v.hom.comm g) (1 : R)
    change v.hom.hom.hom (1 : R) = (N.obj.ρ g).hom (v.hom.hom.hom (1 : R)) at hv
    rw [← hv, sub_self]
  let c : cocycles M :=
    ⟨⟨fun g ↦ s ((E.obj.ρ g).hom e - e),
      ((orbit_locallyConstant E e).sub (IsLocallyConstant.const e)).comp s⟩, by
        intro g h
        apply hi
        change i.hom.hom.hom (s ((E.obj.ρ (g * h)).hom e - e)) =
          i.hom.hom.hom (s ((E.obj.ρ g).hom e - e) +
            (M.obj.ρ g).hom (s ((E.obj.ρ h).hom e - e)))
        rw [his _ (hpge (g * h)), map_add,
          hii, his _ (hpge g), his _ (hpge h)]
        rw [map_sub, E.obj.ρ.map_mul]
        change (E.obj.ρ g).hom ((E.obj.ρ h).hom e) - e =
          (E.obj.ρ g).hom e - e +
            ((E.obj.ρ g).hom ((E.obj.ρ h).hom e) - (E.obj.ρ g).hom e)
        abel⟩
  have hc (g : G) : i.hom.hom.hom (c.val g) = (E.obj.ρ g).hom e - e := his _ (hpge g)
  let t : extensionModule M c ⟶ E := ObjectProperty.homMk
    { hom := ModuleCat.ofHom
        { toFun := fun x ↦ i.hom.hom.hom x.1 + x.2 • e
          map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
          map_smul' := by intro a x; simp [smul_add, mul_smul] }
      comm := by
        intro g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change i.hom.hom.hom ((M.obj.ρ g).hom x.1 + x.2 • c.val g) + x.2 • e =
          (E.obj.ρ g).hom (i.hom.hom.hom x.1 + x.2 • e)
        rw [map_add, map_smul, hc, hii,
          map_add, map_smul, smul_sub]
        abel }
  have hz (m : M.obj.V) : p.hom.hom.hom (i.hom.hom.hom m) = 0 := by
    exact ConcreteCategory.congr_hom (congrArg (fun f ↦ F.map f) z) m
  let φ : extensionComplex M c ⟶ ShortComplex.mk i p z :=
    { τ₁ := 𝟙 M
      τ₂ := t
      τ₃ := v
      comm₁₂ := by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        change i.hom.hom.hom m = i.hom.hom.hom m + (0 : R) • e
        simp
      comm₂₃ := by
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change p.hom.hom.hom (i.hom.hom.hom x.1 + x.2 • e) = v.hom.hom.hom x.2
        rw [map_add, map_smul, hz, he]
        simpa only [zero_add, smul_eq_mul, mul_one] using
          (v.hom.hom.hom.map_smul x.2 (1 : R)).symm }
  refine ⟨c, e, he, hc, ?_⟩
  have h := ShortComplex.ShortExact.extClass_naturality (extension_shortExact M c) hS φ
  change (extensionClass M c).comp (Ext.mk₀ (𝟙 M)) (add_zero 1) =
    (Ext.mk₀ v).comp hS.extClass (zero_add 1) at h
  rw [Ext.comp_mk₀_id] at h
  exact h

/-- Every derived class is represented by a continuous cocycle. -/
theorem comparison_surjective (M : DiscreteModuleCat R G) :
    Function.Surjective (comparison M) := by
  intro ξ
  obtain ⟨E, i, p, z, hS, hξ⟩ := ShortComplex.ShortExact.exists_representative ξ
  obtain ⟨c, hc⟩ := exists_cocycle_of_shortExact M E i p z hS
  exact ⟨classMap M c, (comparison_classMap M c).trans (hc.trans hξ)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Fixed endpoint isomorphisms of triangular extensions identify cocycles
precisely modulo a coboundary. -/
theorem classMap_eq_of_extensionClass_eq (M : DiscreteModuleCat R G)
    (c d : cocycles M) (h : extensionClass M c = extensionClass M d) :
    classMap M c = classMap M d := by
  obtain ⟨e, h₁, h₂⟩ :=
    (ShortComplex.ShortExact.extClass_eq_iff_exists_iso
      (extension_shortExact M c) (extension_shortExact M d)).mp h
  let t : (M.obj.V × R) →ₗ[R] (M.obj.V × R) := e.hom.hom.hom.hom
  have hi (m : M.obj.V) : t (m, 0) = (m, 0) :=
    congrArg (fun f : M ⟶ extensionModule M d ↦ f.hom.hom.hom m) h₁
  have hp (x : M.obj.V × R) : (t x).2 = x.2 :=
    congrArg (fun f : extensionModule M c ⟶ trivialCoefficient R G ↦ f.hom.hom.hom x) h₂
  let m := (t (0, 1)).1
  have ht : t (0, 1) = (m, 1) := Prod.ext rfl (hp (0, 1))
  have htm (n : M.obj.V) : t (n, 1) = (n + m, 1) := by
    have hx : (n, (1 : R)) = (n, 0) + (0, 1) := by simp
    rw [hx, map_add, hi, ht]
    simp
  apply (classMap_eq_iff M c d).mpr
  refine ⟨m, ?_⟩
  apply Subtype.ext
  apply LocallyConstant.ext
  intro g
  have hg := ConcreteCategory.congr_hom (e.hom.hom.comm g) (0, 1)
  change t ((M.obj.ρ g).hom 0 + (1 : R) • c.val g, 1) =
    ((M.obj.ρ g).hom (t (0, 1)).1 + (t (0, 1)).2 • d.val g,
      (t (0, 1)).2) at hg
  simp only [map_zero, one_smul, zero_add, ht, htm] at hg
  have hh := congrArg _root_.Prod.fst hg
  change (M.obj.ρ g).hom m - m = c.val g - d.val g
  dsimp only at hh
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm, add_left_comm, add_assoc] using hh.symm)

/-- Equality of derived classes detects equality of continuous cocycle classes. -/
theorem comparison_injective (M : DiscreteModuleCat R G) :
    Function.Injective (comparison M) := by
  intro x y h
  obtain ⟨c, rfl⟩ := classMap_surjective M x
  obtain ⟨d, rfl⟩ := classMap_surjective M y
  exact classMap_eq_of_extensionClass_eq M c d h

/-- The specified extension-class comparison is invertible: extension classification
gives surjectivity and fixed endpoint isomorphisms give injectivity. -/
theorem comparison_isIso (M : DiscreteModuleCat R G) : IsIso (comparison M) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr ⟨comparison_injective M, comparison_surjective M⟩

/-- Derived first cohomology is identified with continuous cocycles modulo coboundaries by
inverting the specified extension-class morphism. -/
def equivCohomology (M : DiscreteModuleCat R G) :
    Quotient M ≃ₗ[R] cohomologyObject R G 1 M :=
  (@asIso _ _ _ _ (comparison M) (comparison_isIso M)).toLinearEquiv

/-- The forward map of the comparison equivalence is the cocycle extension-class map. -/
theorem equivCohomology_classMap (M : DiscreteModuleCat R G) (c : cocycles M) :
    equivCohomology M (classMap M c) = extensionClass M c := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G]

set_option backward.isDefEq.respectTransparency false in
/-- Two split self-extensions with compatible action differences have an
isomorphism fixing their submodule and quotient. The sections need only be
linear; equivariance of the resulting map follows from their action differences. -/
theorem exists_fixedEnds_equiv_of_compatible_sections
    {k : Type u} [Ring k] {V E F : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]
    [AddCommGroup F] [Module k F]
    (ρ : Representation k G V) (σ : Representation k G E) (τ : Representation k G F)
    (i : V →ₗ[k] E) (p : E →ₗ[k] V) (j : V →ₗ[k] F) (q : F →ₗ[k] V)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hpi : p.comp i = 0) (hqj : q.comp j = 0)
    (hex : LinearMap.range i = LinearMap.ker p)
    (hey : LinearMap.range j = LinearMap.ker q)
    (s : V →ₗ[k] E) (t : V →ₗ[k] F)
    (hs : p.comp s = LinearMap.id) (ht : q.comp t = LinearMap.id)
    (hiG : ∀ g, (σ g).comp i = i.comp (ρ g))
    (hjG : ∀ g, (τ g).comp j = j.comp (ρ g))
    (d : G → Module.End k V)
    (hd : ∀ g v, σ g (s v) = i (d g v) + s (ρ g v))
    (hd' : ∀ g v, τ g (t v) = j (d g v) + t (ρ g v)) :
    ∃ e : E ≃ₗ[k] F, e.toLinearMap.comp i = j ∧
      q.comp e.toLinearMap = p ∧
      ∀ g, e.toLinearMap.comp (σ g) = (τ g).comp e.toLinearMap := by
  classical
  let a : (V × V) →ₗ[k] E :=
    i.comp (LinearMap.fst k V V) + s.comp (LinearMap.snd k V V)
  let b : (V × V) →ₗ[k] F :=
    j.comp (LinearMap.fst k V V) + t.comp (LinearMap.snd k V V)
  have ha (v w : V) : a (v, w) = i v + s w := rfl
  have hb (v w : V) : b (v, w) = j v + t w := rfl
  have hpa (v w : V) : p (a (v, w)) = w := by
    rw [ha, map_add, show p (i v) = 0 from LinearMap.congr_fun hpi v,
      show p (s w) = w from LinearMap.congr_fun hs w, zero_add]
  have hqb (v w : V) : q (b (v, w)) = w := by
    rw [hb, map_add, show q (j v) = 0 from LinearMap.congr_fun hqj v,
      show q (t w) = w from LinearMap.congr_fun ht w, zero_add]
  have ainj : Function.Injective a := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ h
    have hw : w = w' := (hpa v w).symm.trans ((congrArg p h).trans (hpa v' w'))
    subst w'
    have hv : v = v' := hi (add_right_cancel (show i v + s w = i v' + s w from h))
    subst v'
    rfl
  have binj : Function.Injective b := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ h
    have hw : w = w' := (hqb v w).symm.trans ((congrArg q h).trans (hqb v' w'))
    subst w'
    have hv : v = v' := hj (add_right_cancel (show j v + t w = j v' + t w from h))
    subst v'
    rfl
  have asurj : Function.Surjective a := by
    intro x
    have hx : x - s (p x) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, show p (s (p x)) = p x from LinearMap.congr_fun hs (p x), sub_self]
    rw [← hex] at hx
    obtain ⟨v, hv⟩ := hx
    exact ⟨(v, p x), by rw [ha, hv]; abel⟩
  have bsurj : Function.Surjective b := by
    intro x
    have hx : x - t (q x) ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub, show q (t (q x)) = q x from LinearMap.congr_fun ht (q x), sub_self]
    rw [← hey] at hx
    obtain ⟨v, hv⟩ := hx
    exact ⟨(v, q x), by rw [hb, hv]; abel⟩
  let ae := LinearEquiv.ofBijective a ⟨ainj, asurj⟩
  let be := LinearEquiv.ofBijective b ⟨binj, bsurj⟩
  let e := ae.symm.trans be
  have he (v w : V) : e (a (v, w)) = b (v, w) := by
    change be (ae.symm (ae (v, w))) = be (v, w)
    rw [ae.symm_apply_apply]
  refine ⟨e, ?_, ?_, ?_⟩
  · ext v
    change e (i v) = j v
    have h := he v 0
    simpa only [ha, hb, map_zero, add_zero] using h
  · ext x
    obtain ⟨⟨v, w⟩, rfl⟩ := asurj x
    change q (e (a (v, w))) = p (a (v, w))
    rw [he, hpa, hqb]
  · intro g
    ext x
    obtain ⟨⟨v, w⟩, rfl⟩ := asurj x
    have hσ : σ g (a (v, w)) = a (ρ g v + d g w, ρ g w) := by
      rw [ha, map_add, show σ g (i v) = i (ρ g v) from LinearMap.congr_fun (hiG g) v,
        hd, ha, map_add]
      abel
    have hτ : τ g (b (v, w)) = b (ρ g v + d g w, ρ g w) := by
      rw [hb, map_add, show τ g (j v) = j (ρ g v) from LinearMap.congr_fun (hjG g) v,
        hd', hb, map_add]
      abel
    change e (σ g (a (v, w))) = τ g (e (a (v, w)))
    rw [hσ, he, he, hτ]

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat.ContinuousH1
