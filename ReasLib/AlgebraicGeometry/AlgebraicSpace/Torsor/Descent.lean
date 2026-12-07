module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor


/-!
# Descent data for fppf torsors under a group algebraic space

Chosen fibre-product descent data for fppf `G_i`-torsors along an fppf covering
of a scheme, including the canonical datum of a global torsor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits
open GroupAlgebraicSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.GroupAlgebraicSpace.Torsor

variable {S : Scheme.{u}}

variable {I : Type v} (Si : I → Over S)
variable (G : GroupAlgebraicSpace (ofOver (Over.mk (𝟙 S))))

/-- The Yoneda image of a scheme morphism commutes with the structural maps to the base. -/
theorem toBase_comp {U V : Over S} (f : U ⟶ V) :
    ofOverMap f ≫ SchemeRealization.toBase (ofOver V) =
      SchemeRealization.toBase (ofOver U) :=
  rfl

/-- The fibre product `S_i ×_S S_j` as a scheme over `S`. -/
def pair (i j : I) : Over S :=
  Over.mk (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom)

/-- Compatibility of `pr1` with the structure morphisms to `S`. -/
theorem pr1_w (i j : I) :
    pullback.snd (Si i).hom (Si j).hom ≫ (Si j).hom = (pair Si i j).hom := by
  simpa [pair] using (pullback.condition (f := (Si i).hom) (g := (Si j).hom)).symm

/-- The projection `pr₀ : S_i ×_S S_j ⟶ S_i`. -/
def pr0 (i j : I) : pair Si i j ⟶ Si i :=
  Over.homMk (pullback.fst (Si i).hom (Si j).hom) rfl

/-- The projection `pr₁ : S_i ×_S S_j ⟶ S_j`. -/
def pr1 (i j : I) : pair Si i j ⟶ Si j :=
  Over.homMk (pullback.snd (Si i).hom (Si j).hom) (pr1_w Si i j)

/-- `pr0` is induced by `pullback.fst`. -/
theorem pr0_eq (i j : I) :
    pr0 Si i j = Over.homMk (pullback.fst (Si i).hom (Si j).hom) rfl := by
  rfl

/-- `pr1` is induced by `pullback.snd`. -/
theorem pr1_eq (i j : I) :
    pr1 Si i j = Over.homMk (pullback.snd (Si i).hom (Si j).hom) (pr1_w Si i j) := by
  rfl

/-- The triple fibre product `S_i ×_S S_j ×_S S_k` as
`(S_i ×_S S_j) ×_S S_k` over `S`. -/
def triple (i j k : I) : Over S :=
  Over.mk
    (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
      (pair Si i j).hom)

/-- The projection `pr₀₁ : S_i ×_S S_j ×_S S_k ⟶ S_i ×_S S_j`. -/
def pr01 (i j k : I) : triple Si i j k ⟶ pair Si i j :=
  Over.homMk
    (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom) rfl

/-- The two legs of `pr12Scheme` agree over `S`. -/
theorem pr12Scheme_w (i j k : I) :
    (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
        pullback.snd (Si i).hom (Si j).hom) ≫
        (Si j).hom =
      pullback.snd (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom)
          (Si k).hom ≫
        (Si k).hom := by
  rw [Category.assoc, ← pullback.condition (f := (Si i).hom) (g := (Si j).hom)]
  exact pullback.condition (f := pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (g := (Si k).hom)

/-- Underlying scheme map of `pr₁₂`. -/
def pr12Scheme (i j k : I) : (triple Si i j k).left ⟶ (pair Si j k).left :=
  pullback.lift
    (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
      pullback.snd (Si i).hom (Si j).hom)
    (pullback.snd (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom)
    (pr12Scheme_w Si i j k)

/-- `pr12Scheme` lies over `S`. -/
theorem pr12_w (i j k : I) :
    pr12Scheme Si i j k ≫ (pair Si j k).hom = (triple Si i j k).hom := by
  change pullback.lift
      (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
        pullback.snd (Si i).hom (Si j).hom)
      (pullback.snd (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom)
      (pr12Scheme_w Si i j k) ≫
      (pullback.fst (Si j).hom (Si k).hom ≫ (Si j).hom) =
    pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
      (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom)
  rw [← Category.assoc, pullback.lift_fst, Category.assoc, ← pullback.condition]

/-- The projection `pr₁₂ : S_i ×_S S_j ×_S S_k ⟶ S_j ×_S S_k`. -/
def pr12 (i j k : I) : triple Si i j k ⟶ pair Si j k :=
  Over.homMk (pr12Scheme Si i j k) (pr12_w Si i j k)

/-- The two legs of `pr02Scheme` agree over `S`. -/
theorem pr02Scheme_w (i j k : I) :
    (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
        pullback.fst (Si i).hom (Si j).hom) ≫
        (Si i).hom =
      pullback.snd (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom)
          (Si k).hom ≫
        (Si k).hom := by
  simpa [Category.assoc] using
    (pullback.condition (f := pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (g := (Si k).hom))

/-- Underlying scheme map of `pr₀₂`. -/
def pr02Scheme (i j k : I) : (triple Si i j k).left ⟶ (pair Si i k).left :=
  pullback.lift
    (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
      pullback.fst (Si i).hom (Si j).hom)
    (pullback.snd (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom)
    (pr02Scheme_w Si i j k)

/-- `pr02Scheme` lies over `S`. -/
theorem pr02_w (i j k : I) :
    pr02Scheme Si i j k ≫ (pair Si i k).hom = (triple Si i j k).hom := by
  change pullback.lift
      (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
        pullback.fst (Si i).hom (Si j).hom)
      (pullback.snd (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom)
      (pr02Scheme_w Si i j k) ≫
      (pullback.fst (Si i).hom (Si k).hom ≫ (Si i).hom) =
    pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
      (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom)
  rw [← Category.assoc, pullback.lift_fst, Category.assoc]

/-- The projection `pr₀₂ : S_i ×_S S_j ×_S S_k ⟶ S_i ×_S S_k`. -/
def pr02 (i j k : I) : triple Si i j k ⟶ pair Si i k :=
  Over.homMk (pr02Scheme Si i j k) (pr02_w Si i j k)

/-- The two projections `S_ijk ⟶ S_j` agree. -/
theorem pr01_comp_pr1 (i j k : I) :
    pr01 Si i j k ≫ pr1 Si i j = pr12 Si i j k ≫ pr0 Si j k := by
  apply Over.OverMorphism.ext
  dsimp only [Over.comp_left, pr01, pr1, pr12, pr0, Over.homMk,
    CostructuredArrow.homMk, pr12Scheme, pair, triple, Over.mk, CostructuredArrow.mk]
  rw [pullback.lift_fst]

/-- The two projections `S_ijk ⟶ S_i` agree. -/
theorem pr01_comp_pr0 (i j k : I) :
    pr01 Si i j k ≫ pr0 Si i j = pr02 Si i j k ≫ pr0 Si i k := by
  apply Over.OverMorphism.ext
  dsimp only [Over.comp_left, pr01, pr02, pr0, Over.homMk,
    CostructuredArrow.homMk, pr02Scheme, pair, triple, Over.mk, CostructuredArrow.mk]
  rw [pullback.lift_fst]

/-- The two projections `S_ijk ⟶ S_k` agree. -/
theorem pr12_comp_pr1 (i j k : I) :
    pr12 Si i j k ≫ pr1 Si j k = pr02 Si i j k ≫ pr1 Si i k := by
  apply Over.OverMorphism.ext
  dsimp only [Over.comp_left, pr12, pr02, pr1, Over.homMk,
    CostructuredArrow.homMk, pr12Scheme, pr02Scheme, pair, triple,
    Over.mk, CostructuredArrow.mk]
  rw [pullback.lift_snd, pullback.lift_snd]

/-- Restriction of a `G_{S_i}`-action along a morphism of schemes over `S`,
transported to a `G_{S_U}`-action. -/
def restrictAction {U V : Over S} (f : U ⟶ V)
    (X : Action (baseChange G (SchemeRealization.toBase (ofOver V)))) :
    Action (baseChange G (SchemeRealization.toBase (ofOver U))) :=
  (CategoryTheory.Mod.comap
    (((baseChangeCompIso (SchemeRealization.toBase (ofOver V)) (ofOverMap f) G).symm ≪≫
      eqToIso (congrArg (baseChange G) (toBase_comp f)))).inv.hom.hom).obj
    (pullbackAction (ofOverMap f) (baseChange G (SchemeRealization.toBase (ofOver V))) X)

/-- The underlying object of `restrictAction f X` is the slice pullback of `X`. -/
theorem restrictAction_X {U V : Over S} (f : U ⟶ V)
    (X : Action (baseChange G (SchemeRealization.toBase (ofOver V)))) :
    (restrictAction G f X).X = (CategoryTheory.Over.pullback (ofOverMap f)).obj X.X := by
  rfl

/-- Restriction of actions along a composite is the composite of restrictions. -/
def restrictAction_compIso {U V W : Over S} (f : U ⟶ V) (g : V ⟶ W)
    (X : Action (baseChange G (SchemeRealization.toBase (ofOver W)))) :
    restrictAction G (f ≫ g) X ≅ restrictAction G f (restrictAction G g X) :=
  { hom :=
      CategoryTheory.Mod.Hom.mk'
        (eqToHom (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X) (CategoryTheory.Functor.map_comp yoneda f g)) ≫
          ((CategoryTheory.Over.pullbackComp (ofOverMap f) (ofOverMap g)).app X.X).hom)
        sorry
    inv :=
      CategoryTheory.Mod.Hom.mk'
        (((CategoryTheory.Over.pullbackComp (ofOverMap f) (ofOverMap g)).app X.X).inv ≫
          eqToHom (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X) (CategoryTheory.Functor.map_comp yoneda f g).symm))
        sorry
    hom_inv_id := by
      apply CategoryTheory.Mod.hom_ext
      exact (eqToIso (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X)
        (Functor.map_comp yoneda f g)) ≪≫
          (CategoryTheory.Over.pullbackComp (ofOverMap f) (ofOverMap g)).app X.X).hom_inv_id
    inv_hom_id := by
      apply CategoryTheory.Mod.hom_ext
      exact (eqToIso (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X)
        (Functor.map_comp yoneda f g)) ≪≫
          (CategoryTheory.Over.pullbackComp (ofOverMap f) (ofOverMap g)).app X.X).inv_hom_id }

open MonoidalCategory in
/-- Functoriality of `restrictAction` in the action. -/
def restrictAction_mapIso {U V : Over S} (f : U ⟶ V)
    {X Y : Action (baseChange G (SchemeRealization.toBase (ofOver V)))} (e : X ≅ Y) :
    restrictAction G f X ≅ restrictAction G f Y :=
  { hom := CategoryTheory.Mod.Hom.mk'
      ((CategoryTheory.Over.pullback (ofOverMap f)).map e.hom.hom) (by
        let F := CategoryTheory.Over.pullback (ofOverMap f)
        let k : (baseChange G (SchemeRealization.toBase (ofOver U))).X ⟶
            F.obj (baseChange G (SchemeRealization.toBase (ofOver V))).X :=
          (((baseChangeCompIso (SchemeRealization.toBase (ofOver V))
          (ofOverMap f) G).symm ≪≫
            eqToIso (congrArg (baseChange G) (toBase_comp f)))).inv.hom.hom
        change (k ▷ F.obj X.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫
          F.map X.mod.smul) ≫ F.map e.hom.hom =
            (baseChange G (SchemeRealization.toBase (ofOver U))).X ◁ F.map e.hom.hom ≫
              k ▷ F.obj Y.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫
                F.map Y.mod.smul
        simp only [Category.assoc]
        rw [← CategoryTheory.Functor.map_comp, IsModHom.smul_hom,
          CategoryTheory.Functor.map_comp]
        change k ▷ F.obj X.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫
            F.map ((baseChange G (SchemeRealization.toBase (ofOver V))).X ◁ e.hom.hom) ≫
              F.map Y.mod.smul =
          (baseChange G (SchemeRealization.toBase (ofOver U))).X ◁ F.map e.hom.hom ≫
            k ▷ F.obj Y.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫
              F.map Y.mod.smul
        rw [← CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc,
          ← MonoidalCategory.whisker_exchange_assoc])
    inv := CategoryTheory.Mod.Hom.mk'
      ((CategoryTheory.Over.pullback (ofOverMap f)).map e.inv.hom) (by
        let F := CategoryTheory.Over.pullback (ofOverMap f)
        let k : (baseChange G (SchemeRealization.toBase (ofOver U))).X ⟶
            F.obj (baseChange G (SchemeRealization.toBase (ofOver V))).X :=
          (((baseChangeCompIso (SchemeRealization.toBase (ofOver V))
          (ofOverMap f) G).symm ≪≫
            eqToIso (congrArg (baseChange G) (toBase_comp f)))).inv.hom.hom
        change (k ▷ F.obj Y.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫
          F.map Y.mod.smul) ≫ F.map e.inv.hom =
            (baseChange G (SchemeRealization.toBase (ofOver U))).X ◁ F.map e.inv.hom ≫
              k ▷ F.obj X.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫
                F.map X.mod.smul
        simp only [Category.assoc]
        rw [← CategoryTheory.Functor.map_comp, IsModHom.smul_hom,
          CategoryTheory.Functor.map_comp]
        change k ▷ F.obj Y.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫
            F.map ((baseChange G (SchemeRealization.toBase (ofOver V))).X ◁ e.inv.hom) ≫
              F.map X.mod.smul =
          (baseChange G (SchemeRealization.toBase (ofOver U))).X ◁ F.map e.inv.hom ≫
            k ▷ F.obj X.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫
              F.map X.mod.smul
        rw [← CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc,
          ← MonoidalCategory.whisker_exchange_assoc])
    hom_inv_id := by
      apply CategoryTheory.Mod.hom_ext
      change (CategoryTheory.Over.pullback (ofOverMap f)).map e.hom.hom ≫
        (CategoryTheory.Over.pullback (ofOverMap f)).map e.inv.hom = 𝟙 _
      rw [← Functor.map_comp]
      have he := congrArg CategoryTheory.Mod.Hom.hom e.hom_inv_id
      simp only [CategoryTheory.Mod.comp_hom', CategoryTheory.Mod.id_hom'] at he
      rw [he, CategoryTheory.Functor.map_id]
    inv_hom_id := by
      apply CategoryTheory.Mod.hom_ext
      change (CategoryTheory.Over.pullback (ofOverMap f)).map e.inv.hom ≫
        (CategoryTheory.Over.pullback (ofOverMap f)).map e.hom.hom = 𝟙 _
      rw [← Functor.map_comp]
      have he := congrArg CategoryTheory.Mod.Hom.hom e.inv_hom_id
      simp only [CategoryTheory.Mod.comp_hom', CategoryTheory.Mod.id_hom'] at he
      rw [he, CategoryTheory.Functor.map_id] }

/-- The base change `X_i ×_S S_j` as a `G_{S_i ×_S S_j}`-action. -/
def leftRestrict (i j : I) (X : Action (baseChange G (SchemeRealization.toBase (ofOver (Si i))))) :
    Action (baseChange G (SchemeRealization.toBase (ofOver (pair Si i j)))) :=
  restrictAction G (pr0 Si i j) X

/-- The base change `S_i ×_S X_j` as a `G_{S_i ×_S S_j}`-action. -/
def rightRestrict (i j : I) (X : Action (baseChange G (SchemeRealization.toBase (ofOver (Si j))))) :
    Action (baseChange G (SchemeRealization.toBase (ofOver (pair Si i j)))) :=
  restrictAction G (pr1 Si i j) X

/-- Functoriality of `leftRestrict` in the local action. -/
def leftRestrict_mapIso (i j : I)
    {X Y : Action (baseChange G (SchemeRealization.toBase (ofOver (Si i))))} (e : X ≅ Y) :
    leftRestrict Si G i j X ≅ leftRestrict Si G i j Y :=
  restrictAction_mapIso G (pr0 Si i j) e

/-- Functoriality of `rightRestrict` in the local action. -/
def rightRestrict_mapIso (i j : I)
    {X Y : Action (baseChange G (SchemeRealization.toBase (ofOver (Si j))))} (e : X ≅ Y) :
    rightRestrict Si G i j X ≅ rightRestrict Si G i j Y :=
  restrictAction_mapIso G (pr1 Si i j) e

/-- `leftRestrict` is restriction along `pr0`. -/
theorem leftRestrict_eq (i j : I) (X : Action (baseChange G (SchemeRealization.toBase (ofOver (Si i))))) :
    leftRestrict Si G i j X = restrictAction G (pr0 Si i j) X := by
  rfl

/-- `rightRestrict` is restriction along `pr1`. -/
theorem rightRestrict_eq (i j : I) (X : Action (baseChange G (SchemeRealization.toBase (ofOver (Si j))))) :
    rightRestrict Si G i j X = restrictAction G (pr1 Si i j) X := by
  rfl

/-- The pairwise comparison of a descent isomorphism after restriction to a
triple overlap, along `pr₀₁`. -/
def isoRestrict₀₁ (i j k : I)
    {Xi : Action (baseChange G (SchemeRealization.toBase (ofOver (Si i))))}
    {Xj : Action (baseChange G (SchemeRealization.toBase (ofOver (Si j))))}
    (φ : leftRestrict Si G i j Xi ≅ rightRestrict Si G i j Xj) :
    restrictAction G (pr01 Si i j k ≫ pr0 Si i j) Xi ≅
      restrictAction G (pr01 Si i j k ≫ pr1 Si i j) Xj :=
  restrictAction_compIso G (pr01 Si i j k) (pr0 Si i j) Xi ≪≫
    restrictAction_mapIso G (pr01 Si i j k) φ ≪≫
      (restrictAction_compIso G (pr01 Si i j k) (pr1 Si i j) Xj).symm

/-- The pairwise comparison of a descent isomorphism after restriction to a
triple overlap, along `pr₁₂`. -/
def isoRestrict₁₂ (i j k : I)
    {Xj : Action (baseChange G (SchemeRealization.toBase (ofOver (Si j))))}
    {Xk : Action (baseChange G (SchemeRealization.toBase (ofOver (Si k))))}
    (φ : leftRestrict Si G j k Xj ≅ rightRestrict Si G j k Xk) :
    restrictAction G (pr12 Si i j k ≫ pr0 Si j k) Xj ≅
      restrictAction G (pr12 Si i j k ≫ pr1 Si j k) Xk :=
  restrictAction_compIso G (pr12 Si i j k) (pr0 Si j k) Xj ≪≫
    restrictAction_mapIso G (pr12 Si i j k) φ ≪≫
      (restrictAction_compIso G (pr12 Si i j k) (pr1 Si j k) Xk).symm

/-- The pairwise comparison of a descent isomorphism after restriction to a
triple overlap, along `pr₀₂`. -/
def isoRestrict₀₂ (i j k : I)
    {Xi : Action (baseChange G (SchemeRealization.toBase (ofOver (Si i))))}
    {Xk : Action (baseChange G (SchemeRealization.toBase (ofOver (Si k))))}
    (φ : leftRestrict Si G i k Xi ≅ rightRestrict Si G i k Xk) :
    restrictAction G (pr02 Si i j k ≫ pr0 Si i k) Xi ≅
      restrictAction G (pr02 Si i j k ≫ pr1 Si i k) Xk :=
  restrictAction_compIso G (pr02 Si i j k) (pr0 Si i k) Xi ≪≫
    restrictAction_mapIso G (pr02 Si i j k) φ ≪≫
      (restrictAction_compIso G (pr02 Si i j k) (pr1 Si i k) Xk).symm

/-- The cocycle condition on a family of `G_{S_ij}`-equivariant isomorphisms,
after restriction to every `S_i ×_S S_j ×_S S_k`. -/
def IsCocycle (obj : ∀ i, Action (baseChange G (SchemeRealization.toBase (ofOver (Si i)))))
    (iso : ∀ i j, leftRestrict Si G i j (obj i) ≅ rightRestrict Si G i j (obj j)) :
    Prop :=
  ∀ i j k,
    isoRestrict₀₁ Si G i j k (iso i j) ≪≫
        eqToIso (congrArg (fun t ↦ restrictAction G t (obj j)) (pr01_comp_pr1 Si i j k)) ≪≫
          isoRestrict₁₂ Si G i j k (iso j k) =
      eqToIso (congrArg (fun t ↦ restrictAction G t (obj i)) (pr01_comp_pr0 Si i j k)) ≪≫
        isoRestrict₀₂ Si G i j k (iso i k) ≪≫
          (eqToIso (congrArg (fun t ↦ restrictAction G t (obj k))
              (pr12_comp_pr1 Si i j k))).symm

open MonoidalCategory in
/-- The comparison of an iterated pullback action with a direct pullback action
is equivariant after transporting the group along the equality of base maps. -/
theorem pullbackAction_compare_smul {S : Scheme.{u}} {B B' B'' : AlgebraicSpace S}
    (f : B' ⟶ B) (g : B'' ⟶ B') (h : B'' ⟶ B) (w : g ≫ f = h)
    (G : GroupAlgebraicSpace B) (X : Action G) :
    let Y := (CategoryTheory.Mod.comap
      (((baseChangeCompIso f g G).symm ≪≫
        eqToIso (congrArg (baseChange G) w))).inv.hom.hom).obj
          (pullbackAction g (baseChange G f) (pullbackAction f G X))
    let m := ((CategoryTheory.Over.pullbackComp g f).app X.X).inv ≫
      eqToHom (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X) w)
    Y.mod.smul ≫ m =
      (baseChange G h).X ◁ m ≫ (pullbackAction h G X).mod.smul := by
  subst h
  let F := CategoryTheory.Over.pullback (g ≫ f)
  let H := CategoryTheory.Over.pullback f ⋙ CategoryTheory.Over.pullback g
  let e := CategoryTheory.Over.pullbackComp g f
  change (e.hom.app G.X ▷ H.obj X.X ≫
      CategoryTheory.Functor.LaxMonoidal.μ (CategoryTheory.Over.pullback g) _ _ ≫
      (CategoryTheory.Over.pullback g).map
        (CategoryTheory.Functor.LaxMonoidal.μ (CategoryTheory.Over.pullback f) _ _ ≫
          (CategoryTheory.Over.pullback f).map X.mod.smul)) ≫ e.inv.app X.X =
    F.obj G.X ◁ e.inv.app X.X ≫ CategoryTheory.Functor.LaxMonoidal.μ F _ _ ≫ F.map X.mod.smul
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  change e.hom.app G.X ▷ H.obj X.X ≫
      CategoryTheory.Functor.LaxMonoidal.μ H _ _ ≫ H.map X.mod.smul ≫ e.inv.app X.X = _
  rw [e.inv.naturality X.mod.smul]
  change e.hom.app G.X ▷ H.obj X.X ≫
      CategoryTheory.Functor.LaxMonoidal.μ H _ _ ≫ e.inv.app (G.X ⊗ X.X) ≫
        F.map X.mod.smul = _
  rw [NatTrans.IsMonoidal.tensor_assoc]
  simp [tensorHom_def, ← comp_whiskerRight_assoc]
  rfl


/-- Restriction of a global `G`-action along `S_U ⟶ S` versus restriction in
stages along `U ⟶ V ⟶ S`. -/
def restrictPullbackIso {U V : Over S} (f : U ⟶ V) (X : Action G) :
    restrictAction G f (pullbackAction (SchemeRealization.toBase (ofOver V)) G X) ≅ pullbackAction (SchemeRealization.toBase (ofOver U)) G X :=
  { hom :=
      CategoryTheory.Mod.Hom.mk'
        (((CategoryTheory.Over.pullbackComp (ofOverMap f) (SchemeRealization.toBase (ofOver V))).app X.X).inv ≫
          eqToHom (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X) (toBase_comp f)))
        (by
          exact pullbackAction_compare_smul (SchemeRealization.toBase (ofOver V)) (ofOverMap f)
            (SchemeRealization.toBase (ofOver U)) (toBase_comp f) G X)
    inv :=
      CategoryTheory.Mod.Hom.mk'
        (eqToHom (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X) (toBase_comp f).symm) ≫
          ((CategoryTheory.Over.pullbackComp (ofOverMap f) (SchemeRealization.toBase (ofOver V))).app X.X).hom)
        (by
          let Y := restrictAction G f
            (pullbackAction (SchemeRealization.toBase (ofOver V)) G X)
          let Z := pullbackAction (SchemeRealization.toBase (ofOver U)) G X
          letI : ModObj (baseChange G (SchemeRealization.toBase (ofOver U))).X Y.X := Y.mod
          letI : ModObj (baseChange G (SchemeRealization.toBase (ofOver U))).X Z.X := Z.mod
          let e : Y.X ≅ Z.X :=
            ((CategoryTheory.Over.pullbackComp (ofOverMap f)
              (SchemeRealization.toBase (ofOver V))).app X.X).symm ≪≫
                eqToIso (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X)
                  (toBase_comp f))
          letI : IsModHom (baseChange G (SchemeRealization.toBase (ofOver U))).X e.hom :=
            ⟨pullbackAction_compare_smul (SchemeRealization.toBase (ofOver V)) (ofOverMap f)
              (SchemeRealization.toBase (ofOver U)) (toBase_comp f) G X⟩
          exact IsModHom.smul_hom
            (A := (baseChange G (SchemeRealization.toBase (ofOver U))).X) (f := e.inv))
    hom_inv_id := by
      apply CategoryTheory.Mod.hom_ext
      exact ((CategoryTheory.Over.pullbackComp (ofOverMap f)
        (SchemeRealization.toBase (ofOver V))).app X.X).symm.trans
          (eqToIso (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X)
            (toBase_comp f))) |>.hom_inv_id
    inv_hom_id := by
      apply CategoryTheory.Mod.hom_ext
      exact ((CategoryTheory.Over.pullbackComp (ofOverMap f)
        (SchemeRealization.toBase (ofOver V))).app X.X).symm.trans
          (eqToIso (congrArg (fun t ↦ (CategoryTheory.Over.pullback t).obj X.X)
            (toBase_comp f))) |>.inv_hom_id }

/-- Canonical comparison `X_i ×_S S_j ≅ S_i ×_S X_j` of a global `G`-action. -/
def canonicalOverlap (X : Action G) (i j : I) :
    leftRestrict Si G i j (pullbackAction (SchemeRealization.toBase (ofOver (Si i))) G X) ≅
      rightRestrict Si G i j (pullbackAction (SchemeRealization.toBase (ofOver (Si j))) G X) :=
  restrictPullbackIso G (pr0 Si i j) X ≪≫ (restrictPullbackIso G (pr1 Si i j) X).symm

/-- Descent data for fppf torsors under a group algebraic space along an fppf
covering of schemes. -/
structure DescentDatum where
  /-- The family `{S_i → S}` is an fppf covering. -/
  covering : Scheme.FppfCovering Si
  /-- The local `G_i`-actions `X_i` over `S_i`. -/
  obj : ∀ i, Action (baseChange G (SchemeRealization.toBase (ofOver (Si i))))
  /-- Each `X_i` is an fppf `G_i`-torsor. -/
  isTorsor : ∀ i, IsStandardTorsor (baseChange G (SchemeRealization.toBase (ofOver (Si i)))) (obj i) .fppf
  /-- The `G_{S_i ×_S S_j}`-equivariant isomorphisms
  `φ_ij : X_i ×_S S_j ≅ S_i ×_S X_j`. -/
  iso : ∀ i j, leftRestrict Si G i j (obj i) ≅ rightRestrict Si G i j (obj j)
  /-- The family `φ_ij` satisfies the cocycle condition on every
  `S_i ×_S S_j ×_S S_k`. -/
  cocycle : IsCocycle Si G obj iso

namespace DescentDatum

/-- Assemble descent data from an fppf covering, local torsors, equivariant
overlap isomorphisms, and the cocycle condition. -/
def ofIso (covering : Scheme.FppfCovering Si)
    (obj : ∀ i, Action (baseChange G (SchemeRealization.toBase (ofOver (Si i)))))
    (isTorsor : ∀ i, IsStandardTorsor (baseChange G (SchemeRealization.toBase (ofOver (Si i)))) (obj i) .fppf)
    (iso : ∀ i j, leftRestrict Si G i j (obj i) ≅ rightRestrict Si G i j (obj j))
    (cocycle : IsCocycle Si G obj iso) : DescentDatum Si G where
  covering := covering
  obj := obj
  isTorsor := isTorsor
  iso := iso
  cocycle := cocycle

/-- The constructor `ofIso` stores the supplied covering and local actions. -/
theorem ofIso_spec (covering : Scheme.FppfCovering Si)
    (obj : ∀ i, Action (baseChange G (SchemeRealization.toBase (ofOver (Si i)))))
    (isTorsor : ∀ i, IsStandardTorsor (baseChange G (SchemeRealization.toBase (ofOver (Si i)))) (obj i) .fppf)
    (iso : ∀ i j, leftRestrict Si G i j (obj i) ≅ rightRestrict Si G i j (obj j))
    (cocycle : IsCocycle Si G obj iso) :
    (ofIso Si G covering obj isTorsor iso cocycle).covering = covering ∧
      (ofIso Si G covering obj isTorsor iso cocycle).obj = obj := by
  constructor <;> rfl

/-- The overlap isomorphisms stored by `ofIso` are the supplied family `φ_ij`. -/
theorem ofIso_iso (covering : Scheme.FppfCovering Si)
    (obj : ∀ i, Action (baseChange G (SchemeRealization.toBase (ofOver (Si i)))))
    (isTorsor : ∀ i, IsStandardTorsor (baseChange G (SchemeRealization.toBase (ofOver (Si i)))) (obj i) .fppf)
    (iso : ∀ i j, leftRestrict Si G i j (obj i) ≅ rightRestrict Si G i j (obj j))
    (cocycle : IsCocycle Si G obj iso) :
    (ofIso Si G covering obj isTorsor iso cocycle).iso = iso := by
  rfl

/-- Canonical descent data of a global fppf `G`-torsor along an fppf covering. -/
def ofTorsor (hSi : Scheme.FppfCovering Si) (X : Action G)
    (hX : IsStandardTorsor G X .fppf) : DescentDatum Si G where
  covering := hSi
  obj := fun i ↦ pullbackAction (SchemeRealization.toBase (ofOver (Si i))) G X
  isTorsor := fun i ↦ sorry
  iso := fun i j ↦ canonicalOverlap Si G X i j
  cocycle := sorry

/-- The local objects of `ofTorsor` are the slice pullbacks of the global
action. -/
theorem ofTorsor_obj (hSi : Scheme.FppfCovering Si) (X : Action G)
    (hX : IsStandardTorsor G X .fppf) (i : I) :
    (ofTorsor Si G hSi X hX).obj i = pullbackAction (SchemeRealization.toBase (ofOver (Si i))) G X := by
  rfl

/-- The covering stored by `ofTorsor` is the supplied fppf covering. -/
theorem ofTorsor_covering (hSi : Scheme.FppfCovering Si) (X : Action G)
    (hX : IsStandardTorsor G X .fppf) :
    (ofTorsor Si G hSi X hX).covering = hSi := by
  rfl

/-- The overlap isomorphisms of `ofTorsor` are the canonical pullback
comparisons of `X`. -/
theorem ofTorsor_iso (hSi : Scheme.FppfCovering Si) (X : Action G)
    (hX : IsStandardTorsor G X .fppf) (i j : I) :
    (ofTorsor Si G hSi X hX).iso i j = canonicalOverlap Si G X i j := by
  rfl

/-- An effective realisation of descent data: a global fppf `G`-torsor whose
base changes recover the local torsors and the descent isomorphisms `φ_ij`. -/
structure Effectiveness (D : DescentDatum Si G) where
  /-- The global `G`-action over `S`. -/
  X : Action G
  /-- The global action is an fppf `G`-torsor. -/
  isTorsor : IsStandardTorsor G X .fppf
  /-- Base change of `X` to each `S_i` recovers `X_i`. -/
  iso : ∀ i, pullbackAction (SchemeRealization.toBase (ofOver (Si i))) G X ≅ D.obj i
  /-- The descent isomorphisms `φ_ij` are the comparisons of the base-change
  isomorphisms of `X`. -/
  recovers : ∀ i j,
    leftRestrict_mapIso Si G i j (iso i) ≪≫ D.iso i j =
      canonicalOverlap Si G X i j ≪≫ rightRestrict_mapIso Si G i j (iso j)

/-- The identity datum of a global fppf `G`-torsor is effective, realised by
that same torsor. -/
def Effectiveness.ofTorsor (hSi : Scheme.FppfCovering Si) (X : Action G)
    (hX : IsStandardTorsor G X .fppf) :
    (ofTorsor Si G hSi X hX).Effectiveness where
  X := X
  isTorsor := hX
  iso := fun i ↦ Iso.refl _
  recovers := by
    intro i j
    apply Iso.ext
    apply CategoryTheory.Mod.hom_ext
    change
      (CategoryTheory.Over.pullback (ofOverMap (pr0 Si i j))).map
          (𝟙 (pullbackAction (SchemeRealization.toBase (ofOver (Si i))) G X).X) ≫
          (canonicalOverlap Si G X i j).hom.hom =
        (canonicalOverlap Si G X i j).hom.hom ≫
          (CategoryTheory.Over.pullback (ofOverMap (pr1 Si i j))).map
            (𝟙 (pullbackAction (SchemeRealization.toBase (ofOver (Si j))) G X).X)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    change 𝟙 _ ≫ (canonicalOverlap Si G X i j).hom.hom =
      (canonicalOverlap Si G X i j).hom.hom ≫ 𝟙 _
    simp

/-- The global action stored by `Effectiveness.ofTorsor` is the original
action. -/
theorem Effectiveness.ofTorsor_X (hSi : Scheme.FppfCovering Si) (X : Action G)
    (hX : IsStandardTorsor G X .fppf) :
    (Effectiveness.ofTorsor Si G hSi X hX).X = X := by
  rfl

/-- An effective realisation is an fppf `G`-torsor whose overlap comparisons
recover `φ_ij`. -/
theorem Effectiveness.spec {D : DescentDatum Si G} (E : D.Effectiveness) :
    IsStandardTorsor G E.X .fppf ∧
      ∀ i j,
        leftRestrict_mapIso Si G i j (E.iso i) ≪≫ D.iso i j =
          canonicalOverlap Si G E.X i j ≪≫
            rightRestrict_mapIso Si G i j (E.iso j) := by
  exact ⟨E.isTorsor, E.recovers⟩

/-- Effectiveness of fppf-torsor descent data is equivalent to existence of a
global fppf `G`-torsor recovering the local torsors and the descent
isomorphisms `φ_ij`. -/
theorem exists_fppfTorsor_iff [Small.{u} I] (D : DescentDatum Si G) :
    Nonempty D.Effectiveness ↔
      ∃ X : Action G,
        IsStandardTorsor G X .fppf ∧
          ∃ e : ∀ i, pullbackAction (SchemeRealization.toBase (ofOver (Si i))) G X ≅ D.obj i,
            ∀ i j,
              leftRestrict_mapIso Si G i j (e i) ≪≫ D.iso i j =
                canonicalOverlap Si G X i j ≪≫
                  rightRestrict_mapIso Si G i j (e j) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨E.X, E.isTorsor, E.iso, E.recovers⟩
  · rintro ⟨X, hX, e, hrec⟩
    exact ⟨{ X := X, isTorsor := hX, iso := e, recovers := hrec }⟩

/-- Fppf torsors equipped with equivariant descent isomorphisms satisfying the cocycle
condition descend along a small fppf covering to a global torsor recovering the datum. -/
theorem exists_fppfTorsor {S : Scheme.{u}} {I : Type v} [Small.{u} I]
    {Si : I → Over S}
    {G : GroupAlgebraicSpace (ofOver (Over.mk (𝟙 S)))}
    (D : DescentDatum Si G) : Nonempty D.Effectiveness := sorry

end DescentDatum

end AlgebraicGeometry.GroupAlgebraicSpace.Torsor
