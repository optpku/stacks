module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Extension of the base of algebraic spaces

For a morphism `g : S ⟶ S'`, extend a functor of points by taking the coproduct
over lifts of each test scheme's structure morphism through `g`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace

private instance etaleOverIsMultiplicative {S : Scheme.{u}} :
    ((MorphismProperty.over (@Etale)) : MorphismProperty (Over S)).IsMultiplicative := by
  change (MorphismProperty.inverseImage (@Etale : MorphismProperty Scheme.{u}) (Over.forget S)).IsMultiplicative
  infer_instance

private instance etaleOverRespectsIso {S : Scheme.{u}} :
    ((MorphismProperty.over (@Etale)) : MorphismProperty (Over S)).RespectsIso := by
  change (MorphismProperty.inverseImage (@Etale : MorphismProperty Scheme.{u}) (Over.forget S)).RespectsIso
  infer_instance

/-- A morphism of schemes over `S'` induces a morphism over `S` after choosing
a lift of its target's structure morphism through `g : S ⟶ S'`. -/
def restrictIndex {S S' : Scheme.{u}} {T' T'' : Over S'} {g : S ⟶ S'}
    (f : T'' ⟶ T') (φ : T' ⟶ Over.mk g) :
    Over.mk (f ≫ φ).left ⟶ Over.mk φ.left :=
  Over.homMk f.left

/-- The first projection of `restrictIndex f φ` is `f`. -/
@[simp]
theorem restrictIndex_left {S S' : Scheme.{u}} {T' T'' : Over S'} {g : S ⟶ S'}
    (f : T'' ⟶ T') (φ : T' ⟶ Over.mk g) :
    (restrictIndex f φ).left = f.left := rfl

/-- Extension along `g : S ⟶ S'` sends a presheaf `F` to the presheaf whose
sections on `T'` are a lift `φ : T' ⟶ Over.mk g` and a section of `F` on
`T'` viewed over `S` through `φ`. -/
def extendBasePresheaf {S S' : Scheme.{u}} (g : S ⟶ S') (F : (Over S)ᵒᵖ ⥤ Type u) :
    (Over S')ᵒᵖ ⥤ Type u :=
  let obj := fun T' : (Over S')ᵒᵖ ↦
    Σ φ : T'.unop ⟶ Over.mk g, F.obj (op (Over.mk φ.left))
  let map : ∀ {T' T'' : (Over S')ᵒᵖ}, (T' ⟶ T'') → (obj T' ⟶ obj T'') :=
    fun f ↦ ofHom fun σ ↦
      ⟨f.unop ≫ σ.1, F.map (restrictIndex f.unop σ.1).op σ.2⟩
  let laws : (∀ T', map (𝟙 T') = 𝟙 (obj T')) ∧
      (∀ {T' T'' T''' : (Over S')ᵒᵖ} (f : T' ⟶ T'') (h : T'' ⟶ T'''),
        map (f ≫ h) = map f ≫ map h) := by
    constructor
    · intro T'
      apply ConcreteCategory.hom_ext
      rintro ⟨φ, s⟩
      change (⟨𝟙 _ ≫ φ, F.map (restrictIndex (𝟙 _) φ).op s⟩ : obj T') = ⟨φ, s⟩
      simp only [restrictIndex, Over.mk_left, Over.comp_left, Over.id_left,
        Sigma.mk.injEq, Category.id_comp, heq_eq_eq, true_and]
      change F.map (𝟙 (op (Over.mk φ.left))) s = s
      simp
    · intro T' T'' T''' f h
      apply ConcreteCategory.hom_ext
      rintro ⟨φ, s⟩
      change (⟨(h.unop ≫ f.unop) ≫ φ,
        F.map (restrictIndex (h.unop ≫ f.unop) φ).op s⟩ : obj T''') =
          ⟨h.unop ≫ (f.unop ≫ φ), F.map (restrictIndex h.unop (f.unop ≫ φ)).op
            (F.map (restrictIndex f.unop φ).op s)⟩
      congr 1
      rw [← types_comp_apply, ← F.map_comp]
      congr 2
  { obj := obj, map := map, map_id := laws.1, map_comp := laws.2 }

/-- Evaluating `extendBasePresheaf g F` on `T'` is the coproduct of the values of `F` over
morphisms `T' ⟶ Over.mk g`. -/
theorem extendBasePresheaf_map_apply {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : (Over S)ᵒᵖ ⥤ Type u) {T' T'' : Over S'} (f : T'' ⟶ T')
    (φ : T' ⟶ Over.mk g) (s : F.obj (op (Over.mk φ.left))) :
    (extendBasePresheaf g F).map f.op ⟨φ, s⟩ =
      ⟨f ≫ φ, F.map (restrictIndex f φ).op s⟩ := rfl

/-- A morphism of presheaves over `S` induces a morphism of their `j_!` coproduct
presheaves over `S'`. -/
def extendBasePresheafMap {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    extendBasePresheaf g F ⟶ extendBasePresheaf g G where
  app T' := ofHom fun σ ↦ ⟨σ.1, α.app (op (Over.mk σ.1.left)) σ.2⟩
  naturality := by
    intro T' T'' f
    ext ⟨φ, s⟩
    apply Sigma.mk.inj_iff.mpr
    refine ⟨rfl, ?_⟩
    exact heq_of_eq (ConcreteCategory.congr_hom (α.naturality (restrictIndex f.unop φ).op) s)

/-- Applying `extendBasePresheafMap` keeps the index and applies `α` on the corresponding
summand. -/
theorem extendBasePresheafMap_apply {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} (α : F ⟶ G) {T' : Over S'}
    (φ : T' ⟶ Over.mk g) (s : F.obj (op (Over.mk φ.left))) :
    (extendBasePresheafMap g α).app (op T') ⟨φ, s⟩ =
      ⟨φ, α.app (op (Over.mk φ.left)) s⟩ := rfl

/-- Assemble a morphism `T' ⟶ j(X)` from an index `φ : T' ⟶ S` over `S'` and a morphism
over `S` into `X`. -/
def homOfIndex {S S' : Scheme.{u}} (g : S ⟶ S') {X : Over S} {T' : Over S'}
    (φ : T' ⟶ Over.mk g) (β : Over.mk φ.left ⟶ X) :
    T' ⟶ (Over.map g).obj X :=
  Over.homMk β.left (by
    change β.left ≫ X.hom ≫ g = T'.hom
    rw [← Category.assoc, Over.w β]
    exact Over.w φ)

/-- The underlying scheme morphism of `homOfIndex g φ β` is `β.left`. -/
@[simp]
theorem homOfIndex_left {S S' : Scheme.{u}} (g : S ⟶ S') {X : Over S} {T' : Over S'}
    (φ : T' ⟶ Over.mk g) (β : Over.mk φ.left ⟶ X) :
    (homOfIndex g φ β).left = β.left := rfl

/-- The index `T' ⟶ Over.mk g` associated to a morphism `T' ⟶ j(X)`. -/
def indexOfHom {S S' : Scheme.{u}} (g : S ⟶ S') {X : Over S} {T' : Over S'}
    (α : T' ⟶ (Over.map g).obj X) : T' ⟶ Over.mk g :=
  Over.homMk (α.left ≫ X.hom) (by
    simpa only [Over.map_obj_hom, Over.mk_hom, Category.assoc] using Over.w α)

/-- The underlying scheme morphism of `indexOfHom g α` is `α.left ≫ X.hom`. -/
@[simp]
theorem indexOfHom_left {S S' : Scheme.{u}} (g : S ⟶ S') {X : Over S} {T' : Over S'}
    (α : T' ⟶ (Over.map g).obj X) :
    (indexOfHom g α).left = α.left ≫ X.hom := rfl

/-- The morphism over `S` into `X` associated to a morphism `T' ⟶ j(X)`. -/
def homOverOfHom {S S' : Scheme.{u}} (g : S ⟶ S') {X : Over S} {T' : Over S'}
    (α : T' ⟶ (Over.map g).obj X) :
    Over.mk (indexOfHom g α).left ⟶ X :=
  Over.homMk α.left

/-- The underlying scheme morphism of `homOverOfHom g α` is `α.left`. -/
@[simp]
theorem homOverOfHom_left {S S' : Scheme.{u}} (g : S ⟶ S') {X : Over S} {T' : Over S'}
    (α : T' ⟶ (Over.map g).obj X) :
    (homOverOfHom g α).left = α.left := rfl

private theorem overHom_heq_of_left_eq {C : Type*} [Category C] {S A : C}
    {f f' : A ⟶ S} {X : Over S} (β : Over.mk f ⟶ X) (β' : Over.mk f' ⟶ X)
    (h : β.left = β'.left) : HEq β β' := by
  have hf : f = f' := (Over.w β).symm.trans
    ((congrArg (fun k ↦ k ≫ X.hom) h).trans (Over.w β'))
  cases hf
  exact heq_of_eq (Over.OverMorphism.ext h)

/-- The coproduct extension of a representable presheaf represents the same scheme
viewed over the new base. -/
def extendBasePresheafYonedaIso {S S' : Scheme.{u}} (g : S ⟶ S') (X : Over S) :
    extendBasePresheaf g (yoneda.obj X) ≅ yoneda.obj ((Over.map g).obj X) :=
  let forward : ∀ T' : (Over S')ᵒᵖ,
      (extendBasePresheaf g (yoneda.obj X)).obj T' →
        (yoneda.obj ((Over.map g).obj X)).obj T' :=
    fun T' element ↦ homOfIndex g element.1 element.2
  let inverse : ∀ T' : (Over S')ᵒᵖ,
      (yoneda.obj ((Over.map g).obj X)).obj T' →
        (extendBasePresheaf g (yoneda.obj X)).obj T' :=
    fun T' morphism ↦ ⟨indexOfHom g morphism, homOverOfHom g morphism⟩
  let laws : (∀ T', Function.LeftInverse (inverse T') (forward T')) ∧
      (∀ T', Function.RightInverse (inverse T') (forward T')) ∧
      (∀ {T' T'' : (Over S')ᵒᵖ} (morphism : T' ⟶ T''),
        (extendBasePresheaf g (yoneda.obj X)).map morphism ≫ ofHom (forward T'') =
          ofHom (forward T') ≫ (yoneda.obj ((Over.map g).obj X)).map morphism) := by
    refine ⟨?_, ?_, ?_⟩
    · intro T' ⟨φ, β⟩
      apply Sigma.ext
      · apply Over.OverMorphism.ext
        exact Over.w β
      · exact overHom_heq_of_left_eq _ _ rfl
    · intro T' α
      apply Over.OverMorphism.ext
      rfl
    · intro T' T'' f
      ext ⟨φ, β⟩
      apply Over.OverMorphism.ext
      rfl
  NatIso.ofComponents (fun T' ↦ Equiv.toIso
    { toFun := forward T'
      invFun := inverse T'
      left_inv := laws.1 T'
      right_inv := laws.2.1 T' }) laws.2.2

/-- The forward map of `extendBasePresheafYonedaIso` packages an index and a slice morphism
into a morphism over `S'`. -/
theorem extendBasePresheafYonedaIso_hom_apply {S S' : Scheme.{u}} (g : S ⟶ S')
    (X : Over S) {T' : Over S'} (φ : T' ⟶ Over.mk g) (β : Over.mk φ.left ⟶ X) :
    (extendBasePresheafYonedaIso g X).hom.app (op T') ⟨φ, β⟩ = homOfIndex g φ β := rfl

/-- The inverse map of `extendBasePresheafYonedaIso` splits a morphism over `S'` into its
index and its morphism over `S`. -/
theorem extendBasePresheafYonedaIso_inv_apply {S S' : Scheme.{u}} (g : S ⟶ S')
    (X : Over S) {T' : Over S'} (α : T' ⟶ (Over.map g).obj X) :
    (extendBasePresheafYonedaIso g X).inv.app (op T') α =
      ⟨indexOfHom g α, homOverOfHom g α⟩ := rfl

/-- The canonical unit sends a section to the summand indexed by its structure map
to the original base. -/
def extendBasePresheafUnit {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : (Over S)ᵒᵖ ⥤ Type u) : F ⟶ (Over.map g).op ⋙ extendBasePresheaf g F where
  app T := ofHom fun element ↦ ⟨Over.homMk T.unop.hom, element⟩
  naturality := by
    intro T T' f
    apply ConcreteCategory.hom_ext
    intro s
    have aux : ∀ (U V : Over S) (a : V ⟶ U) (s : F.obj (op U)),
        (⟨Over.homMk V.hom, F.map a.op s⟩ :
          (extendBasePresheaf g F).obj (op ((Over.map g).obj V))) =
        ⟨(Over.map g).map a ≫ Over.homMk U.hom,
          F.map (restrictIndex ((Over.map g).map a) (Over.homMk U.hom)).op s⟩ := by
      intro U V a s
      obtain ⟨A, t, rfl⟩ := U.mk_surjective
      obtain ⟨B, t', rfl⟩ := V.mk_surjective
      obtain ⟨a, ha, rfl⟩ := Over.homMk_surjective a
      change B ⟶ A at a
      change a ≫ t = t' at ha
      subst t'
      rfl
    exact aux T.unop T'.unop f.unop s

/-- The coproduct presheaf with its canonical unit is the left Kan extension along
the opposite of the change-of-base localization functor. -/
instance instIsLeftKanExtensionExtendBasePresheaf {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : (Over S)ᵒᵖ ⥤ Type u) :
    (extendBasePresheaf g F).IsLeftKanExtension (extendBasePresheafUnit g F) := by
  let desc (G : (Over S')ᵒᵖ ⥤ Type u) (β : F ⟶ (Over.map g).op ⋙ G) :
      extendBasePresheaf g F ⟶ G :=
    { app := fun T' ↦ ofHom fun σ ↦
        G.map (Over.homMk (𝟙 T'.unop.left) (by simpa using Over.w σ.1) :
          T'.unop ⟶ (Over.map g).obj (Over.mk σ.1.left)).op (β.app _ σ.2)
      naturality := by
        intro V W f
        ext ⟨φ, s⟩
        have hn := ConcreteCategory.congr_hom (β.naturality (restrictIndex f.unop φ).op) s
        simp only [types_comp_apply] at hn
        let k₀ : V.unop ⟶ (Over.map g).obj (Over.mk φ.left) :=
          Over.homMk (𝟙 _) (by simpa using Over.w φ)
        let k₁ : W.unop ⟶ (Over.map g).obj (Over.mk (f.unop ≫ φ).left) :=
          Over.homMk (𝟙 _) (by simpa using Over.w (f.unop ≫ φ))
        change G.map k₁.op
          (β.app (op (Over.mk (f.unop ≫ φ).left)) (F.map (restrictIndex f.unop φ).op s)) =
            G.map f (G.map k₀.op (β.app (op (Over.mk φ.left)) s))
        change β.app (op (Over.mk (f.unop ≫ φ).left))
            (F.map (restrictIndex f.unop φ).op s) =
          G.map ((Over.map g).map (restrictIndex f.unop φ)).op
            (β.app (op (Over.mk φ.left)) s) at hn
        rw [hn]
        have hk : ((Over.map g).map (restrictIndex f.unop φ)).op ≫ k₁.op = k₀.op ≫ f := by
          apply Quiver.Hom.unop_inj
          apply Over.OverMorphism.ext
          simp [k₀, k₁, restrictIndex]
        calc
          G.map k₁.op (G.map ((Over.map g).map (restrictIndex f.unop φ)).op
              (β.app (op (Over.mk φ.left)) s)) =
            G.map (((Over.map g).map (restrictIndex f.unop φ)).op ≫ k₁.op)
              (β.app (op (Over.mk φ.left)) s) :=
            (ConcreteCategory.congr_hom (G.map_comp _ _) _).symm
          _ = G.map (k₀.op ≫ f) (β.app (op (Over.mk φ.left)) s) := by rw [hk]
          _ = G.map f (G.map k₀.op (β.app (op (Over.mk φ.left)) s)) :=
            ConcreteCategory.congr_hom (G.map_comp _ _) _ }
  refine ⟨⟨IsInitial.ofUniqueHom
    (fun e ↦ StructuredArrow.homMk (desc e.right e.hom) ?_) ?_⟩⟩
  · ext U s
    rcases U with ⟨U⟩
    obtain ⟨A, t, rfl⟩ := U.mk_surjective
    change e.right.map (𝟙 _) (e.hom.app _ s) = e.hom.app _ s
    simp
  · intro e m
    apply StructuredArrow.hom_ext
    ext V σ
    rcases σ with ⟨φ, s⟩
    let U : Over S := Over.mk φ.left
    let k : V.unop ⟶ (Over.map g).obj U :=
      Over.homMk (𝟙 _) (by simpa [U] using Over.w φ)
    have hn := ConcreteCategory.congr_hom (m.right.naturality k.op)
      ((extendBasePresheafUnit g F).app (op U) s)
    have hm := ConcreteCategory.congr_hom (NatTrans.congr_app m.w (op U)) s
    change m.right.app (op ((Over.map g).obj U))
      ((extendBasePresheafUnit g F).app (op U) s) = e.hom.app (op U) s at hm
    change m.right.app V ((extendBasePresheaf g F).map k.op
      ((extendBasePresheafUnit g F).app (op U) s)) =
        e.right.map k.op (m.right.app (op ((Over.map g).obj U))
          ((extendBasePresheafUnit g F).app (op U) s)) at hn
    rw [hm] at hn
    convert hn using 1
    · change m.right.app V _ = m.right.app V _
      congr 1
      change (⟨φ, s⟩ : (extendBasePresheaf g F).obj V) = _
      simp [extendBasePresheaf, extendBasePresheafUnit, restrictIndex, k, U]
      constructor
      · apply Over.OverMorphism.ext
        simp
      · change s = F.map (𝟙 (op U)) s
        simp
    · rfl


/-- Restriction along slice morphisms with the same scheme map agrees after transport. -/
private theorem presheaf_map_heq_of_left_eq {S A : Scheme.{u}}
    (G : (Over S)ᵒᵖ ⥤ Type u) {f f' : A ⟶ S} {X : Over S}
    (a : Over.mk f ⟶ X) (a' : Over.mk f' ⟶ X) (ha : a.left = a'.left)
    (s : G.obj (op X)) : HEq (G.map a.op s) (G.map a'.op s) := by
  have hf : f = f' := (Over.w a).symm.trans
    ((congrArg (fun k ↦ k ≫ X.hom) ha).trans (Over.w a'))
  cases hf
  exact heq_of_eq (congrArg (fun k ↦ G.map k.op s) (Over.OverMorphism.ext ha))

/-- Extension along a morphism of base schemes preserves the fppf sheaf condition. -/
theorem isSheaf_extendBasePresheaf {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : (Over S)ᵒᵖ ⥤ Type u)
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S') (extendBasePresheaf g F) := by
  rw [isSheaf_iff_isSheaf_of_type] at hF ⊢
  intro T R hR
  obtain ⟨I, V, a, rfl⟩ := R.exists_eq_ofArrows
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate]
  apply (Presieve.isSheafFor_arrows_iff _ _).mpr
  intro x hx
  -- First descend the structure-map indices, using subcanonicity.
  have hidx : Presieve.Arrows.Compatible (yoneda.obj (Over.mk g)) a
      (fun i ↦ (x i).1) := by
    intro i j W f h w
    exact congrArg Sigma.fst (hx i j W f h w)
  have hrep := (isSheaf_iff_isSheaf_of_type _ _).mp (ofOver_isSheaf (Over.mk g))
  obtain ⟨φ, hφ, hφuniq⟩ :=
    (Presieve.isSheafFor_arrows_iff _ _).mp
      ((Presieve.isSheafFor_iff_generate _).mpr (hrep _ hR)) _ hidx
  let U : Over S := Over.mk φ.left
  let W : I → Over S := fun i ↦ Over.mk (x i).1.left
  let b : ∀ i, W i ⟶ U := fun i ↦ Over.homMk (a i).left
    (congrArg (fun k ↦ k.left) (hφ i))
  have hb : Sieve.ofArrows W b ∈ (Scheme.fppfTopology.over S) U := by
    rw [Scheme.fppfTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    change Sieve.ofArrows (fun i ↦ (V i).left) (fun i ↦ (a i).left) ∈
      Scheme.fppfTopology T.left
    simpa only [Scheme.fppfTopology.mem_over_iff, Sieve.overEquiv_ofArrows] using hR
  -- The same cover, with its descended structure maps, is a cover over S.
  have hsec : Presieve.Arrows.Compatible F b (fun i ↦ (x i).2) := by
    intro i j Z f h w
    let Z' : Over S' := (Over.map g).obj Z
    let f' : Z' ⟶ V i := Over.homMk f.left (by
      change f.left ≫ (V i).hom = Z.hom ≫ g
      rw [← Over.w (x i).1, ← Category.assoc]
      exact congrArg (fun k ↦ k ≫ g) (Over.w f))
    let h' : Z' ⟶ V j := Over.homMk h.left (by
      change h.left ≫ (V j).hom = Z.hom ≫ g
      rw [← Over.w (x j).1, ← Category.assoc]
      exact congrArg (fun k ↦ k ≫ g) (Over.w h))
    have hw : f' ≫ a i = h' ≫ a j := by
      apply Over.OverMorphism.ext
      exact congrArg (fun k ↦ k.left) w
    have he := (Sigma.mk.inj (hx i j Z' f' h' hw)).2
    exact eq_of_heq ((presheaf_map_heq_of_left_eq F f
      (restrictIndex f' (x i).1) rfl (x i).2).trans
        (he.trans (presheaf_map_heq_of_left_eq F
          (restrictIndex h' (x j).1) h rfl (x j).2)))
  obtain ⟨s, hs, hsuniq⟩ :=
    (Presieve.isSheafFor_arrows_iff _ _).mp
      ((Presieve.isSheafFor_iff_generate _).mpr (hF _ hb)) _ hsec
  refine ⟨⟨φ, s⟩, ?_, ?_⟩
  · intro i
    apply Sigma.ext
    · exact hφ i
    · exact (presheaf_map_heq_of_left_eq F (restrictIndex (a i) φ)
        (b i) rfl s).trans (heq_of_eq (hs i))
  · rintro ⟨ψ, t⟩ ht
    have hψ : ψ = φ := hφuniq ψ (fun i ↦ congrArg Sigma.fst (ht i))
    cases hψ
    have ht' : ∀ i, F.map (b i).op t = (x i).2 := by
      intro i
      exact eq_of_heq ((presheaf_map_heq_of_left_eq F (b i)
        (restrictIndex (a i) φ) rfl t).trans (Sigma.mk.inj (ht i)).2)
    exact congrArg (fun z ↦ (⟨φ, z⟩ : (extendBasePresheaf g F).obj (op T)))
      (hsuniq t ht')

/-- A section of a supplied pullback square of types, using its actual limiting lift. -/
def pullbackPoint {P X Y Z : Type u} {l : P ⟶ X} {r : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback l r f g)
    (x : X) (y : Y) (w : f x = g y) : P :=
  (PullbackCone.IsLimit.equivPullbackObj h.isLimit).symm ⟨⟨x, y⟩, w⟩

/-- Pointwise specified pullback sections give the actual natural limiting lift.
The supplied equalities and uniqueness are only the laws of that specified function. -/
theorem isPullback_of_pointLift {C : Type (u + 1)} [Category.{u} C]
    {P X Y Z : Cᵒᵖ ⥤ Type u} (l : P ⟶ X) (r : P ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) (w : l ≫ f = r ≫ g)
    (lift : ∀ (V : Cᵒᵖ) (x : X.obj V) (y : Y.obj V), f.app V x = g.app V y → P.obj V)
    (fac_l : ∀ V x y h, l.app V (lift V x y h) = x)
    (fac_r : ∀ V x y h, r.app V (lift V x y h) = y)
    (uniq : ∀ V (z : P.obj V) x y h,
      l.app V z = x → r.app V z = y → z = lift V x y h) : IsPullback l r f g :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun c ↦
      { app := fun V ↦ ofHom fun z ↦
          lift V (c.fst.app V z) (c.snd.app V z) (congrArg (fun k ↦ k z) (NatTrans.congr_app c.condition V))
        naturality := by
          intro V W a
          apply ConcreteCategory.hom_ext
          intro z
          change lift W (c.fst.app W (c.pt.map a z)) (c.snd.app W (c.pt.map a z)) _ =
            P.map a (lift V (c.fst.app V z) (c.snd.app V z) _)
          apply (uniq W _ _ _ _ ?_ ?_).symm
          · rw [← types_comp_apply, l.naturality, types_comp_apply, fac_l]
            exact (ConcreteCategory.congr_hom (c.fst.naturality a) z).symm
          · rw [← types_comp_apply, r.naturality, types_comp_apply, fac_r]
            exact (ConcreteCategory.congr_hom (c.snd.naturality a) z).symm })
    (by intro c; ext V z; exact fac_l _ _ _ _)
    (by intro c; ext V z; exact fac_r _ _ _ _)
    (by
      intro c m hm₁ hm₂
      ext V z
      exact uniq _ _ _ _ _
        (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ V) z)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ V) z)))

/-- The section of the original presheaf selected by the displayed summand of a test section. -/
private def extendBaseTestSection {S S' : Scheme.{u}} (g : S ⟶ S')
    {G : (Over S)ᵒᵖ ⥤ Type u} {T : Over S'}
    (α : yoneda.obj T ⟶ extendBasePresheaf g G) :
    yoneda.obj (Over.mk (yonedaEquiv α).1.left) ⟶ G :=
  yonedaEquiv.symm (yonedaEquiv α).2

/-- The representing scheme is the original supplied pullback, viewed over the new base. -/
private def extendBasePullback {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g G) : Over S' :=
  (Over.map g).obj (hη.pullback (extendBaseTestSection g α))

/-- The second projection retains the original pullback's underlying scheme map. -/
private def extendBasePullbackSnd {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g G) :
    extendBasePullback g hη α ⟶ T :=
  Over.homMk (hη.snd (extendBaseTestSection g α)).left (by
    change (hη.snd (extendBaseTestSection g α)).left ≫ T.hom =
      (hη.pullback (extendBaseTestSection g α)).hom ≫ g
    rw [← Over.w (yonedaEquiv α).1, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ g) (Over.w (hη.snd (extendBaseTestSection g α))))

/-- The first projection is the original represented projection and the actual Yoneda comparison. -/
private def extendBasePullbackFst {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g G) :
    yoneda.obj (extendBasePullback g hη α) ⟶ extendBasePresheaf g F :=
  (extendBasePresheafYonedaIso g (hη.pullback (extendBaseTestSection g α))).inv ≫
    extendBasePresheafMap g (hη.fst (extendBaseTestSection g α))

/-- Equality of extended sections identifies their actual structure-map indices. -/
private theorem extendBasePullback_index {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} {η : F ⟶ G} {T V : Over S'}
    (α : yoneda.obj T ⟶ extendBasePresheaf g G)
    (x : (extendBasePresheaf g F).obj (op V)) (y : V ⟶ T)
    (h : (extendBasePresheafMap g η).app (op V) x = α.app (op V) y) :
    x.1 = y ≫ (yonedaEquiv α).1 := by
  exact (congrArg Sigma.fst h).trans
    (congrArg Sigma.fst (map_yonedaEquiv α y)).symm

/-- The new section lift uses the original represented pullback's actual lift after
transporting its section along the equality of the displayed structure-map indices. -/
private def extendBasePullbackLift {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T V : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g G)
    (x : (extendBasePresheaf g F).obj (op V)) (y : V ⟶ T)
    (h : (extendBasePresheafMap g η).app (op V) x = α.app (op V) y) :
    V ⟶ extendBasePullback g hη α := by
  let φ := (yonedaEquiv α).1
  let β := extendBaseTestSection g α
  let V₀ : Over S := Over.mk (y ≫ φ).left
  let x₀ : F.obj (op V₀) := Eq.mp
    (congrArg (fun ψ : V ⟶ Over.mk g ↦ F.obj (op (Over.mk ψ.left)))
      (extendBasePullback_index g α x y h)) x.2
  let y₀ : V₀ ⟶ Over.mk φ.left := restrictIndex y φ
  let z := pullbackPoint ((hη.isPullback β).app (op V₀)) x₀ y₀ (by
    have hh := h.trans (map_yonedaEquiv α y).symm
    have hi := extendBasePullback_index g α x y h
    rcases x with ⟨ψ, s⟩
    dsimp at hi
    cases hi
    exact eq_of_heq (Sigma.mk.inj hh).2)
  exact homOfIndex g (y ≫ φ) z

/-- Evaluating a representable test section respects equality of the underlying scheme map. -/
private theorem presheaf_app_heq_of_left_eq {S A : Scheme.{u}}
    {G : (Over S)ᵒᵖ ⥤ Type u} {f f' : A ⟶ S} {X : Over S}
    (α : yoneda.obj X ⟶ G) (a : Over.mk f ⟶ X) (a' : Over.mk f' ⟶ X)
    (ha : a.left = a'.left) : HEq (α.app _ a) (α.app _ a') := by
  have hf : f = f' := (Over.w a).symm.trans
    ((congrArg (fun k ↦ k ≫ X.hom) ha).trans (Over.w a'))
  cases hf
  exact heq_of_eq (congrArg (fun k ↦ α.app _ k) (Over.OverMorphism.ext ha))

/-- The given original pullback represents the extended map over each supplied test section. -/
private theorem extendBasePullback_isPullback {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} {η : F ⟶ G} (h : yoneda.relativelyRepresentable η)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g G) :
    IsPullback (extendBasePullbackFst g h α) (yoneda.map (extendBasePullbackSnd g h α))
      (extendBasePresheafMap g η) α := by
  exact isPullback_of_pointLift _ _ _ _ (by
    ext V z
    change (extendBasePresheafMap g η).app V
      ((extendBasePullbackFst g h α).app V z) =
        α.app V (z ≫ extendBasePullbackSnd g h α)
    rw [← map_yonedaEquiv α (z ≫ extendBasePullbackSnd g h α)]
    apply Sigma.ext
    · apply Over.OverMorphism.ext
      change z.left ≫ (h.pullback (extendBaseTestSection g α)).hom =
        (z.left ≫ (h.snd (extendBaseTestSection g α)).left) ≫ (yonedaEquiv α).1.left
      rw [Category.assoc]
      exact congrArg (fun k ↦ z.left ≫ k) (Over.w (h.snd (extendBaseTestSection g α))).symm
    · have hw := ConcreteCategory.congr_hom
        (NatTrans.congr_app (h.w (extendBaseTestSection g α))
          (op (Over.mk (indexOfHom g z).left))) (homOverOfHom g z)
      change η.app _ ((h.fst (extendBaseTestSection g α)).app _ (homOverOfHom g z)) =
        (extendBaseTestSection g α).app _
          (homOverOfHom g z ≫ h.snd (extendBaseTestSection g α)) at hw
      exact (heq_of_eq hw).trans (presheaf_map_heq_of_left_eq G
        (homOverOfHom g z ≫ h.snd (extendBaseTestSection g α))
        (restrictIndex (z ≫ extendBasePullbackSnd g h α) (yonedaEquiv α).1)
        rfl (yonedaEquiv α).2))
    (fun V x y hxy ↦ extendBasePullbackLift g h α x y hxy)
    (by
      intro V x y hxy
      have hi := extendBasePullback_index g α x y hxy
      rcases x with ⟨ψ, s⟩
      dsimp at hi
      cases hi
      let φ := (yonedaEquiv α).1
      let β := extendBaseTestSection g α
      have hxy₀ : η.app _ s = β.app _ (restrictIndex y φ) := by
        have hh := hxy.trans (map_yonedaEquiv α y).symm
        exact eq_of_heq (Sigma.mk.inj hh).2
      let z := pullbackPoint ((h.isPullback β).app _) s (restrictIndex y φ) hxy₀
      change (⟨indexOfHom g (homOfIndex g (y ≫ φ) z),
        (h.fst β).app _ (homOverOfHom g (homOfIndex g (y ≫ φ) z))⟩ :
          (extendBasePresheaf g F).obj V) = ⟨y ≫ φ, s⟩
      apply Sigma.ext
      · apply Over.OverMorphism.ext
        exact Over.w z
      · exact (presheaf_app_heq_of_left_eq (h.fst β)
          (homOverOfHom g (homOfIndex g (y ≫ φ) z)) z rfl).trans
            (heq_of_eq (PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
              ((h.isPullback β).app _).isLimit _)))
    (by
      intro V x y hxy
      apply Over.OverMorphism.ext
      dsimp only [yoneda_map_app, extendBasePullbackLift, homOfIndex_left,
        Over.comp_left, extendBasePullbackSnd]
      exact congrArg (fun k : Over.mk (y ≫ (yonedaEquiv α).1).left ⟶
          Over.mk (yonedaEquiv α).1.left ↦ k.left)
        (PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
          ((h.isPullback (extendBaseTestSection g α)).app _).isLimit _))
    (by
      intro V z x y hxy hx hy
      have hi := extendBasePullback_index g α x y hxy
      rcases x with ⟨ψ, s⟩
      dsimp at hi
      cases hi
      let φ := (yonedaEquiv α).1
      let β := extendBaseTestSection g α
      have hxy₀ : η.app _ s = β.app _ (restrictIndex y φ) := by
        have hh := hxy.trans (map_yonedaEquiv α y).symm
        exact eq_of_heq (Sigma.mk.inj hh).2
      let z' := pullbackPoint ((h.isPullback β).app _) s (restrictIndex y φ) hxy₀
      change z ≫ extendBasePullbackSnd g h α = y at hy
      let z₀ : Over.mk (y ≫ φ).left ⟶ h.pullback β := Over.homMk z.left (by
        change z.left ≫ (h.pullback β).hom = y.left ≫ φ.left
        exact (congrArg (fun k ↦ z.left ≫ k) (Over.w (h.snd β))).symm.trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun k ↦ k.left ≫ φ.left) hy)))
      change (⟨indexOfHom g z, (h.fst β).app _ (homOverOfHom g z)⟩ :
        (extendBasePresheaf g F).obj V) = ⟨y ≫ φ, s⟩ at hx
      have hx₀ : (h.fst β).app _ z₀ = s :=
        eq_of_heq ((presheaf_app_heq_of_left_eq (h.fst β)
          (homOverOfHom g z) z₀ rfl).symm.trans (Sigma.mk.inj hx).2)
      have hy₀ : z₀ ≫ h.snd β = restrictIndex y φ :=
        Over.OverMorphism.ext (congrArg (fun k ↦ k.left) hy)
      have hz : z₀ = z' := by
        apply PullbackCone.IsLimit.type_ext ((h.isPullback β).app _).isLimit
        · exact hx₀.trans (PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
            ((h.isPullback β).app (op (Over.mk (y ≫ φ).left))).isLimit
              ⟨⟨s, restrictIndex y φ⟩, hxy₀⟩).symm
        · exact hy₀.trans (PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
            ((h.isPullback β).app (op (Over.mk (y ≫ φ).left))).isLimit
              ⟨⟨s, restrictIndex y φ⟩, hxy₀⟩).symm
      apply Over.OverMorphism.ext
      change z.left = z'.left
      exact congrArg (fun k ↦ k.left) hz)

/-- Coproduct extension preserves relative representability. -/
theorem extendBasePresheafMap_representable {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η) :
    yoneda.relativelyRepresentable (extendBasePresheafMap g η) := by
  intro T α
  exact ⟨extendBasePullback g hη α, extendBasePullbackSnd g hη α,
    extendBasePullbackFst g hη α, extendBasePullback_isPullback g hη α⟩

/-- Extension preserves a scheme-morphism property by retaining the original
representing scheme and its identical underlying second projection. -/
theorem extendBasePresheafMap_etale {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S)ᵒᵖ ⥤ Type u} {η : F ⟶ G}
    (hη : (MorphismProperty.over (@Etale)).presheaf η) :
    (MorphismProperty.over (@Etale)).presheaf (extendBasePresheafMap g η) := by
  apply MorphismProperty.relative.of_exists
  intro T α
  exact ⟨extendBasePullback g hη.rep α, extendBasePullbackFst g hη.rep α,
    extendBasePullbackSnd g hη.rep α, extendBasePullback_isPullback g hη.rep α,
    hη.property_snd (extendBaseTestSection g α)⟩

/-- The original atlas scheme is viewed over the new base. -/
private def extendBaseAtlas {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    Over S' :=
  (Over.map g).obj F.atlas.choose

/-- The new atlas map is the actual extension of the given original atlas. -/
private def extendBaseAtlasMap {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    yoneda.obj (extendBaseAtlas g F) ⟶ extendBasePresheaf g F.functorOfPoints :=
  (extendBasePresheafYonedaIso g F.atlas.choose).inv ≫
    extendBasePresheafMap g F.atlas.choose_spec.choose

/-- Extending a represented étale map `h_X ⟶ G` and transporting along `h_{j(X)} ≅ j_! h_X`
retains the original represented pullbacks and étale projections. -/
theorem extendBasePresheafYonedaMap_etale {S S' : Scheme.{u}} (g : S ⟶ S') {X : Over S}
    {G : (Over S)ᵒᵖ ⥤ Type u} {η : yoneda.obj X ⟶ G}
    (hη : (MorphismProperty.over (@Etale)).presheaf η) :
    (MorphismProperty.over (@Etale)).presheaf
      ((extendBasePresheafYonedaIso g X).inv ≫ extendBasePresheafMap g η) := by
  exact ((MorphismProperty.over (@Etale)).presheaf).comp_mem _ _
    (((MorphismProperty.over (@Etale)).presheaf).of_isIso _)
    (extendBasePresheafMap_etale g hη)

/-- The atlas representation and its étale scheme projections retain actual original factors. -/
private theorem extendBaseAtlas_etale {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    (MorphismProperty.over (@Etale)).presheaf (extendBaseAtlasMap g F) :=
  extendBasePresheafYonedaMap_etale g F.atlas.choose_spec.choose_spec.1

/-- Local lifts extend in the summand indexed by their structure map to the original base. -/
theorem extendBasePresheafYonedaMap_locallySurjective {S S' : Scheme.{u}} (g : S ⟶ S')
    {J : GrothendieckTopology Scheme.{u}}
    {X : Over S} {G : (Over S)ᵒᵖ ⥤ Type u} {η : yoneda.obj X ⟶ G}
    (hη : Presheaf.IsLocallySurjective (J.over S) η) :
    Presheaf.IsLocallySurjective (J.over S')
      ((extendBasePresheafYonedaIso g X).inv ≫ extendBasePresheafMap g η) := by
  letI := hη
  constructor
  intro V σ
  rcases σ with ⟨φ, s⟩
  rw [GrothendieckTopology.mem_over_iff]
  have hcover := Presheaf.imageSieve_mem (J.over S) η s
  rw [GrothendieckTopology.mem_over_iff] at hcover
  refine J.superset_covering ?_ hcover
  intro W f hf
  rw [Sieve.overEquiv_iff] at hf ⊢
  rcases hf with ⟨z, hz⟩
  let f' : Over.mk (f ≫ V.hom) ⟶ V := Over.homMk f
  let φ' : Over.mk (f ≫ V.hom) ⟶ Over.mk g := f' ≫ φ
  refine ⟨(extendBasePresheafYonedaIso g X).hom.app _ ⟨φ', z⟩, ?_⟩
  change (extendBasePresheafMap g η).app _
      ((extendBasePresheafYonedaIso g X).inv.app _
        ((extendBasePresheafYonedaIso g X).hom.app _ ⟨φ', z⟩)) =
    (extendBasePresheaf g G).map f'.op ⟨φ, s⟩
  have hid : (extendBasePresheafYonedaIso g X).inv.app _
      ((extendBasePresheafYonedaIso g X).hom.app _ ⟨φ', z⟩) = ⟨φ', z⟩ :=
    ConcreteCategory.congr_hom ((extendBasePresheafYonedaIso g X).hom_inv_id_app _) _
  rw [hid]
  change (⟨φ', η.app _ z⟩ :
    (extendBasePresheaf g G).obj _) =
      ⟨f' ≫ φ, G.map (restrictIndex f' φ).op s⟩
  congr 1


/-- Original local atlas lifts remain local atlas lifts in their specified structure-map summands. -/
private theorem extendBaseAtlas_locallySurjective {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : AlgebraicSpace S) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S') (extendBaseAtlasMap g F) :=
  extendBasePresheafYonedaMap_locallySurjective g F.atlas.choose_spec.choose_spec.2

/-- The first extended section supplied by an arbitrary test pair. -/
private def extendBaseDiagonalFirst {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) :=
  yonedaEquiv (α ≫ prod.fst)

/-- The second extended section supplied by the same arbitrary test pair. -/
private def extendBaseDiagonalSecond {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) :=
  yonedaEquiv (α ≫ prod.snd)

/-- The actual equality scheme of the two possibly different lifts to the original base. -/
private def extendBaseDiagonalEqualizer {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) : Over S :=
  Over.mk (equalizer.ι (extendBaseDiagonalFirst g F α).1.left
    (extendBaseDiagonalSecond g F α).1.left ≫ (extendBaseDiagonalFirst g F α).1.left)

/-- The equality scheme restricts the first original section. -/
private def extendBaseDiagonalFirstMap {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) :
    extendBaseDiagonalEqualizer g F α ⟶ Over.mk (extendBaseDiagonalFirst g F α).1.left :=
  Over.homMk (equalizer.ι _ _) rfl

/-- The equalizer condition gives the same actual structure map for the second section. -/
private def extendBaseDiagonalSecondMap {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) :
    extendBaseDiagonalEqualizer g F α ⟶ Over.mk (extendBaseDiagonalSecond g F α).1.left :=
  Over.homMk (equalizer.ι _ _) (equalizer.condition _ _).symm

/-- The two original sections now have the same base, so the supplied original diagonal represents them. -/
private def extendBaseDiagonalPair {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) :
    yoneda.obj (extendBaseDiagonalEqualizer g F α) ⟶ F.functorOfPoints ⨯ F.functorOfPoints :=
  prod.lift
    (yonedaEquiv.symm (F.functorOfPoints.map (extendBaseDiagonalFirstMap g F α).op
      (extendBaseDiagonalFirst g F α).2))
    (yonedaEquiv.symm (F.functorOfPoints.map (extendBaseDiagonalSecondMap g F α).op
      (extendBaseDiagonalSecond g F α).2))

/-- The actual original coincidence scheme, viewed over the new base. -/
private def extendBaseDiagonalPullback {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) : Over S' :=
  (Over.map g).obj (F.representableDiagonal.pullback (extendBaseDiagonalPair g F α))

/-- Compose the original diagonal projection with the actual base-lift equalizer inclusion. -/
private def extendBaseDiagonalSnd {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) : extendBaseDiagonalPullback g F α ⟶ T :=
  Over.homMk ((F.representableDiagonal.snd (extendBaseDiagonalPair g F α)).left ≫
    equalizer.ι (extendBaseDiagonalFirst g F α).1.left (extendBaseDiagonalSecond g F α).1.left)
    (by
      change ((F.representableDiagonal.snd (extendBaseDiagonalPair g F α)).left ≫
        equalizer.ι _ _) ≫ T.hom =
          (F.representableDiagonal.pullback (extendBaseDiagonalPair g F α)).hom ≫ g
      rw [← Over.w (extendBaseDiagonalFirst g F α).1]
      simpa only [Category.assoc, extendBaseDiagonalEqualizer, Over.mk_hom] using
        congrArg (fun k ↦ k ≫ g)
          (Over.w (F.representableDiagonal.snd (extendBaseDiagonalPair g F α))))

/-- Extend the given diagonal model's original first projection. -/
private def extendBaseDiagonalFst {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints) :
    yoneda.obj (extendBaseDiagonalPullback g F α) ⟶ extendBasePresheaf g F.functorOfPoints :=
  (extendBasePresheafYonedaIso g
    (F.representableDiagonal.pullback (extendBaseDiagonalPair g F α))).inv ≫
      extendBasePresheafMap g (F.representableDiagonal.fst (extendBaseDiagonalPair g F α))

/-- The diagonal lift first factors the test map through the native equality scheme,
then uses the given original diagonal's actual represented pullback lift. -/
private def extendBaseDiagonalLift {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S)
    {T V : Over S'} (α : yoneda.obj T ⟶ extendBasePresheaf g F.functorOfPoints ⨯
      extendBasePresheaf g F.functorOfPoints)
    (x : (extendBasePresheaf g F.functorOfPoints).obj (op V)) (y : V ⟶ T)
    (h : (Limits.diag (extendBasePresheaf g F.functorOfPoints)).app (op V) x = α.app (op V) y) :
    V ⟶ extendBaseDiagonalPullback g F α := by
  let V₀ : Over S := Over.mk x.1.left
  have hfst : x = (α ≫ prod.fst).app (op V) y := by
    have hf := congrArg (fun t ↦ (prod.fst :
      extendBasePresheaf g F.functorOfPoints ⨯ extendBasePresheaf g F.functorOfPoints ⟶
        extendBasePresheaf g F.functorOfPoints).app (op V) t) h
    change ((Limits.diag (extendBasePresheaf g F.functorOfPoints) ≫ prod.fst).app (op V)) x = (α ≫ prod.fst).app (op V) y at hf
    simpa using hf
  have hsnd : x = (α ≫ prod.snd).app (op V) y := by
    have hf := congrArg (fun t ↦ (prod.snd :
      extendBasePresheaf g F.functorOfPoints ⨯ extendBasePresheaf g F.functorOfPoints ⟶
        extendBasePresheaf g F.functorOfPoints).app (op V) t) h
    change ((Limits.diag (extendBasePresheaf g F.functorOfPoints) ≫ prod.snd).app (op V)) x = (α ≫ prod.snd).app (op V) y at hf
    simpa using hf
  have hidx₁ : x.1 = y ≫ (extendBaseDiagonalFirst g F α).1 :=
    (congrArg Sigma.fst hfst).trans
      (congrArg Sigma.fst (map_yonedaEquiv (α ≫ prod.fst) y)).symm
  have hidx₂ : x.1 = y ≫ (extendBaseDiagonalSecond g F α).1 :=
    (congrArg Sigma.fst hsnd).trans
      (congrArg Sigma.fst (map_yonedaEquiv (α ≫ prod.snd) y)).symm
  let e := equalizer.lift y.left (show y.left ≫ (extendBaseDiagonalFirst g F α).1.left =
      y.left ≫ (extendBaseDiagonalSecond g F α).1.left from
    congrArg (fun k ↦ k.left) (hidx₁.symm.trans hidx₂))
  let e₀ : V₀ ⟶ extendBaseDiagonalEqualizer g F α := Over.homMk e (by
    change e ≫ (equalizer.ι _ _ ≫ (extendBaseDiagonalFirst g F α).1.left) = x.1.left
    rw [← Category.assoc, equalizer.lift_ι]
    exact congrArg (fun k ↦ k.left) hidx₁.symm)
  let z := pullbackPoint ((F.representableDiagonal.isPullback
    (extendBaseDiagonalPair g F α)).app (op V₀)) x.2 e₀ (by
      apply yonedaEquiv.symm.injective
      apply prod.hom_ext
      · apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
        change ((Limits.diag F.functorOfPoints ≫ prod.fst).app (op V₀)) x.2 =
          ((extendBaseDiagonalPair g F α ≫ prod.fst).app (op V₀)) e₀
        simp only [extendBaseDiagonalPair, Limits.diag, prod.lift_fst]
        change x.2 = F.functorOfPoints.map e₀.op
          (F.functorOfPoints.map (extendBaseDiagonalFirstMap g F α).op
            (extendBaseDiagonalFirst g F α).2)
        rw [← types_comp_apply, ← F.functorOfPoints.map_comp]
        have hh := hfst.trans (map_yonedaEquiv (α ≫ prod.fst) y).symm
        exact eq_of_heq ((Sigma.ext_iff.mp hh).2.trans
          (presheaf_map_heq_of_left_eq F.functorOfPoints
            (restrictIndex y (extendBaseDiagonalFirst g F α).1)
            (e₀ ≫ extendBaseDiagonalFirstMap g F α)
            (by simp [e₀, e, extendBaseDiagonalFirstMap, restrictIndex])
            (extendBaseDiagonalFirst g F α).2))
      · apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
        change ((Limits.diag F.functorOfPoints ≫ prod.snd).app (op V₀)) x.2 =
          ((extendBaseDiagonalPair g F α ≫ prod.snd).app (op V₀)) e₀
        simp only [extendBaseDiagonalPair, Limits.diag, prod.lift_snd]
        change x.2 = F.functorOfPoints.map e₀.op
          (F.functorOfPoints.map (extendBaseDiagonalSecondMap g F α).op
            (extendBaseDiagonalSecond g F α).2)
        rw [← types_comp_apply, ← F.functorOfPoints.map_comp]
        have hh := hsnd.trans (map_yonedaEquiv (α ≫ prod.snd) y).symm
        exact eq_of_heq ((Sigma.ext_iff.mp hh).2.trans
          (presheaf_map_heq_of_left_eq F.functorOfPoints
            (restrictIndex y (extendBaseDiagonalSecond g F α).1)
            (e₀ ≫ extendBaseDiagonalSecondMap g F α)
            (by simp [e₀, e, extendBaseDiagonalSecondMap, restrictIndex])
            (extendBaseDiagonalSecond g F α).2)))
  exact homOfIndex g x.1 z

/-- The extended diagonal is represented by the actual original coincidence scheme
on the actual equality locus of the two structure-map lifts. -/
private theorem extendBase_representableDiagonal {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : AlgebraicSpace S) :
    yoneda.relativelyRepresentable (Limits.diag (extendBasePresheaf g F.functorOfPoints)) := by
  apply Functor.relativelyRepresentable.diag_of_map_from_obj
  intro T α
  let U : Over S := Over.mk (yonedaEquiv α).1.left
  let i : T ≅ (Over.map g).obj U := Over.isoMk (Iso.refl _) (by
    simpa [U] using Over.w (yonedaEquiv α).1)
  let β := extendBaseTestSection g α
  have hβ : yoneda.relativelyRepresentable β :=
    Functor.relativelyRepresentable.of_diag F.representableDiagonal β
  have hext := extendBasePresheafMap_representable g hβ
  have hf : α = yoneda.map i.hom ≫
      (extendBasePresheafYonedaIso g U).inv ≫ extendBasePresheafMap g β := by
    apply yonedaEquiv.injective
    rw [← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    change yonedaEquiv α = ⟨indexOfHom g i.hom, β.app _ (homOverOfHom g i.hom)⟩
    apply Sigma.ext
    · apply Over.OverMorphism.ext
      simp [i, indexOfHom, U]
    · have hs : β.app _ (𝟙 U) = (yonedaEquiv α).2 := by
        change F.functorOfPoints.map (𝟙 (op U)) (yonedaEquiv α).2 = (yonedaEquiv α).2
        simp
      exact ((presheaf_app_heq_of_left_eq β (homOverOfHom g i.hom) (𝟙 U)
        (by rfl)).trans (heq_of_eq hs)).symm
  rw [hf]
  exact (yoneda.relativelyRepresentable).comp_mem _ _
    ((yoneda.relativelyRepresentable).of_isIso _)
    ((yoneda.relativelyRepresentable).comp_mem _ _
      ((yoneda.relativelyRepresentable).of_isIso _) hext)

/-- Coproduct extension of the functor of points of an algebraic space is an fppf sheaf
with representable diagonal and a representable étale locally-surjective atlas. -/
theorem extendBase_spec {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S') (extendBasePresheaf g F.functorOfPoints) ∧
      yoneda.relativelyRepresentable (Limits.diag (extendBasePresheaf g F.functorOfPoints)) ∧
        ∃ (U : Over S') (p : yoneda.obj U ⟶ (extendBasePresheaf g F.functorOfPoints)),
          (MorphismProperty.over (@Etale)).presheaf p ∧
            Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S') p := by
  exact ⟨isSheaf_extendBasePresheaf g F.functorOfPoints F.isSheaf,
    extendBase_representableDiagonal g F, extendBaseAtlas g F, extendBaseAtlasMap g F,
    extendBaseAtlas_etale g F, extendBaseAtlas_locallySurjective g F⟩

/-- View an algebraic space over `S` as an algebraic space over `S'` along
`g : S ⟶ S'`, using the coproduct extension of its functor of points. -/
def extendBase {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    AlgebraicSpace S' :=
  ofFunctor (extendBasePresheaf g F.functorOfPoints) (extendBase_spec g F).1
    (extendBase_spec g F).2.1 (extendBase_spec g F).2.2

/-- The functor of points of `extendBase g F` is the coproduct presheaf `extendBasePresheaf`. -/
@[simp]
theorem extendBase_functorOfPoints {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : AlgebraicSpace S) :
    (extendBase g F).functorOfPoints = extendBasePresheaf g F.functorOfPoints := rfl

/-- Sections of the extended presheaf are the coproduct over lifts of the structure map. -/
theorem extendBasePresheaf_obj {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : (Over S)ᵒᵖ ⥤ Type u) (T' : Over S') :
    (extendBasePresheaf g F).obj (op T') =
      Σ φ : T' ⟶ Over.mk g, F.obj (op (Over.mk φ.left)) := rfl

/-- Restriction of presheaves along `j = Over.map g` is precomposition with `(Over.map g).op`. -/
abbrev baseChangePresheaf {S S' : Scheme.{u}} (g : S ⟶ S')
    (F' : (Over S')ᵒᵖ ⥤ Type u) : (Over S)ᵒᵖ ⥤ Type u :=
  (Over.map g).op ⋙ F'

/-- Evaluating `baseChangePresheaf g F'` on a morphism over `S` is evaluation of `F'` after
applying `Over.map g`. -/
theorem baseChangePresheaf_app {S S' : Scheme.{u}} (g : S ⟶ S')
    (F' : (Over S')ᵒᵖ ⥤ Type u) {T T' : Over S} (f : T ⟶ T') :
    (baseChangePresheaf g F').map f.op = F'.map ((Over.map g).map f).op := rfl

/-- The inverse image of a representable presheaf along `j = Over.map g` is the representable
presheaf of the chosen pullback `S ×_{S'} X'`. -/
def baseChangePresheafYonedaIso {S S' : Scheme.{u}} (g : S ⟶ S') (X' : Over S') :
    baseChangePresheaf g (yoneda.obj X') ≅ yoneda.obj ((Over.pullback g).obj X') :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso ((Over.mapPullbackAdj g).homEquiv T.unop X')) (by
      intro T T' f
      ext α
      exact (Over.mapPullbackAdj g).homEquiv_naturality_left f.unop α)

/-- The forward map of `baseChangePresheafYonedaIso` is the adjunction equivalence
`Over.map g ⊣ Over.pullback g`. -/
theorem baseChangePresheafYonedaIso_hom_apply {S S' : Scheme.{u}} (g : S ⟶ S')
    (X' : Over S') {T : Over S} (α : (Over.map g).obj T ⟶ X') :
    (baseChangePresheafYonedaIso g X').hom.app (op T) α =
      (Over.mapPullbackAdj g).homEquiv T X' α := rfl

/-- If `F'` is an fppf sheaf on `Over S'`, then `baseChangePresheaf g F'` is an fppf sheaf on
`Over S`. -/
theorem isSheaf_baseChangePresheaf {S S' : Scheme.{u}} (g : S ⟶ S')
    (F' : (Over S')ᵒᵖ ⥤ Type u)
    (hF' : Presheaf.IsSheaf (Scheme.fppfTopology.over S') F') :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (baseChangePresheaf g F') :=
  (Over.map g).op_comp_isSheaf_of_isSheaf _ _ F' hF'

/-- A restricted test section is an original section on the same scheme viewed over the old base. -/
private def baseChangeTestSection {S S' : Scheme.{u}} (g : S ⟶ S')
    {G : (Over S')ᵒᵖ ⥤ Type u} {T : Over S}
    (α : yoneda.obj T ⟶ baseChangePresheaf g G) :
    yoneda.obj ((Over.map g).obj T) ⟶ G :=
  let testSection : (baseChangePresheaf g G).obj (op T) := yonedaEquiv α
  yonedaEquiv.symm testSection

/-- Rebase the original representing scheme using its actual projection to the given test scheme. -/
private def baseChangePullback {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g G) : Over S :=
  Over.mk ((hη.snd (baseChangeTestSection g α)).left ≫ T.hom)

/-- Viewing the rebased representing scheme over the old base recovers the original model. -/
private def baseChangePullbackViewedIso {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g G) :
    (Over.map g).obj (baseChangePullback g hη α) ≅ hη.pullback (baseChangeTestSection g α) :=
  Over.isoMk (Iso.refl _) (by
    simpa only [Iso.refl_hom, Category.id_comp, Over.map_obj_hom,
      baseChangePullback, Over.mk_hom, Category.assoc] using
      (Over.w (hη.snd (baseChangeTestSection g α))).symm)

/-- The rebased second projection has exactly the original representing scheme morphism. -/
private def baseChangePullbackSnd {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g G) :
    baseChangePullback g hη α ⟶ T :=
  Over.homMk (hη.snd (baseChangeTestSection g α)).left rfl

/-- The first projection evaluates the original represented projection on the actual rebasing isomorphism. -/
private def baseChangePullbackFst {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g G) :
    yoneda.obj (baseChangePullback g hη α) ⟶ baseChangePresheaf g F :=
  yonedaEquiv.symm ((hη.fst (baseChangeTestSection g α)).app _
    (baseChangePullbackViewedIso g hη α).hom)

/-- The restricted represented pullback has the original universal section lift,
with its underlying scheme map rebased by the supplied cone projection. -/
private def baseChangePullbackLift {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T V : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g G)
    (x : (baseChangePresheaf g F).obj (op V)) (y : V ⟶ T)
    (h : (Functor.whiskerLeft (Over.map g).op η).app (op V) x = α.app (op V) y) :
    V ⟶ baseChangePullback g hη α := by
  let β := baseChangeTestSection g α
  have hxy : η.app (op ((Over.map g).obj V)) x =
      β.app (op ((Over.map g).obj V)) ((Over.map g).map y) := by
    change η.app (op ((Over.map g).obj V)) x =
      (baseChangePresheaf g G).map y.op (yonedaEquiv α)
    exact h.trans (map_yonedaEquiv α y).symm
  let z := pullbackPoint ((hη.isPullback β).app (op ((Over.map g).obj V)))
    x ((Over.map g).map y) hxy
  have hz : z ≫ hη.snd β = (Over.map g).map y :=
    PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
      ((hη.isPullback β).app (op ((Over.map g).obj V))).isLimit _
  exact Over.homMk z.left (by
    change z.left ≫ ((hη.snd β).left ≫ T.hom) = V.hom
    rw [← Category.assoc, ← Over.comp_left, hz, Over.map_map_left, Over.w y])

/-- Restriction retains the actual represented pullback square. -/
private theorem baseChangePullback_isPullback {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G} (h : yoneda.relativelyRepresentable η)
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g G) :
    IsPullback (baseChangePullbackFst g h α) (yoneda.map (baseChangePullbackSnd g h α))
      (Functor.whiskerLeft (Over.map g).op η) α := by
  exact isPullback_of_pointLift _ _ _ _ (by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    rw [← map_yonedaEquiv α (baseChangePullbackSnd g h α)]
    have hcomp : (baseChangePullbackViewedIso g h α).hom ≫
        h.snd (baseChangeTestSection g α) =
          (Over.map g).map (baseChangePullbackSnd g h α) := by
      apply Over.OverMorphism.ext
      rfl
    change _ = (baseChangePresheaf g G).map (baseChangePullbackSnd g h α).op
      (yonedaEquiv α)
    rw [baseChangePresheaf_app]
    rw [← hcomp]
    simpa [baseChangePullbackFst, baseChangePullbackSnd,
      baseChangePullbackViewedIso, baseChangeTestSection, hcomp] using
      congrArg (fun k ↦ k.app
        (op ((Over.map g).obj (baseChangePullback g h α)))
        (baseChangePullbackViewedIso g h α).hom)
        (h.w (baseChangeTestSection g α)))
    (fun V x y hxy ↦ baseChangePullbackLift g h α x y hxy)
    (by
      intro V x y hxy
      have hzfst := PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
        ((h.isPullback (baseChangeTestSection g α)).app
          (op ((Over.map g).obj V.unop))).isLimit
        ⟨⟨x, (Over.map g).map y⟩, by
          change η.app (op ((Over.map g).obj V.unop)) x =
            (baseChangePresheaf g G).map y.op (yonedaEquiv α)
          exact hxy.trans (map_yonedaEquiv α y).symm⟩
      have hn := ConcreteCategory.congr_hom
        ((h.fst (baseChangeTestSection g α)).naturality
          ((Over.map g).map (baseChangePullbackLift g h α x y hxy)).op)
        (baseChangePullbackViewedIso g h α).hom
      let z := pullbackPoint
        ((h.isPullback (baseChangeTestSection g α)).app
          (op ((Over.map g).obj V.unop)))
        x ((Over.map g).map y) (by
          change η.app (op ((Over.map g).obj V.unop)) x =
            (baseChangePresheaf g G).map y.op (yonedaEquiv α)
          exact hxy.trans (map_yonedaEquiv α y).symm)
      have hq : (Over.map g).map (baseChangePullbackLift g h α x y hxy) ≫
          (baseChangePullbackViewedIso g h α).hom = z := by
        apply Over.OverMorphism.ext
        rfl
      have hleft : (h.fst (baseChangeTestSection g α)).app
          (op ((Over.map g).obj V.unop)) z = x := by
        dsimp [z, pullbackPoint]
        exact hzfst
      rw [← hq] at hleft
      simpa [baseChangePullbackFst, baseChangePullbackLift,
        baseChangeTestSection, baseChangePullbackViewedIso] using hn.symm.trans hleft)
    (by
      intro V x y hxy
      have hz := PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
        ((h.isPullback (baseChangeTestSection g α)).app
          (op ((Over.map g).obj V.unop))).isLimit
        ⟨⟨x, (Over.map g).map y⟩, by
          change η.app (op ((Over.map g).obj V.unop)) x =
            (baseChangeTestSection g α).app (op ((Over.map g).obj V.unop))
              ((Over.map g).map y)
          change η.app (op ((Over.map g).obj V.unop)) x =
            (baseChangePresheaf g G).map y.op (yonedaEquiv α)
          exact hxy.trans (map_yonedaEquiv α y).symm⟩
      apply Over.OverMorphism.ext
      dsimp [baseChangePullbackSnd, baseChangePullbackLift,
        baseChangeTestSection, pullbackPoint]
      exact congrArg (fun k ↦ k.left) hz)
    (by
      intro V z x y hxy hx hy
      let β := baseChangeTestSection g α
      have hx' : F.map ((Over.map g).map z).op
            (((h.fst β).app (op ((Over.map g).obj (baseChangePullback g h α))))
              (baseChangePullbackViewedIso g h α).hom) = x := by
        simpa [baseChangePullbackFst, baseChangeTestSection, β,
          baseChangePullbackViewedIso] using hx
      have hxf := ConcreteCategory.congr_hom
        ((h.fst β).naturality ((Over.map g).map z).op)
        (baseChangePullbackViewedIso g h α).hom
      change (h.fst β).app (op ((Over.map g).obj V.unop))
          ((Over.map g).map z ≫ (baseChangePullbackViewedIso g h α).hom) =
        F.map ((Over.map g).map z).op
          (((h.fst β).app
            (op ((Over.map g).obj (baseChangePullback g h α))))
              (baseChangePullbackViewedIso g h α).hom) at hxf
      have hqfst : (h.fst β).app
          (op ((Over.map g).obj V.unop))
            ((Over.map g).map z ≫ (baseChangePullbackViewedIso g h α).hom) = x := by
        simpa only [yoneda_map_app, types_comp_apply] using hxf.trans hx'
      have hy' : z ≫ baseChangePullbackSnd g h α = y := by
        simpa [baseChangePullbackSnd] using hy
      have hcomp : (baseChangePullbackViewedIso g h α).hom ≫ h.snd β =
          (Over.map g).map (baseChangePullbackSnd g h α) := by
        apply Over.OverMorphism.ext
        rfl
      have hqsnd : (Over.map g).map z ≫
            (baseChangePullbackViewedIso g h α).hom ≫ h.snd β =
          (Over.map g).map y := by
        rw [hcomp, ← Functor.map_comp]
        exact congrArg (Over.map g).map hy'
      have hxy' : η.app (op ((Over.map g).obj V.unop)) x =
          β.app (op ((Over.map g).obj V.unop)) ((Over.map g).map y) := by
        change η.app (op ((Over.map g).obj V.unop)) x =
          (baseChangePresheaf g G).map y.op (yonedaEquiv α)
        exact hxy.trans (map_yonedaEquiv α y).symm
      let z' := pullbackPoint ((h.isPullback β).app
          (op ((Over.map g).obj V.unop))) x ((Over.map g).map y) hxy'
      have hqeq : (Over.map g).map z ≫
            (baseChangePullbackViewedIso g h α).hom = z' := by
        apply ((PullbackCone.IsLimit.equivPullbackObj
          ((h.isPullback β).app (op ((Over.map g).obj V.unop))).isLimit).injective)
        apply Subtype.ext
        apply Prod.ext
        · exact hqfst.trans (by
            simpa [z', pullbackPoint] using
              PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst
                ((h.isPullback β).app (op ((Over.map g).obj V.unop))).isLimit _)
        · exact hqsnd.trans (by
            simpa [z', pullbackPoint] using
              PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd
                ((h.isPullback β).app (op ((Over.map g).obj V.unop))).isLimit _)
      apply Over.OverMorphism.ext
      have hleft := congrArg (fun k ↦ k.left) hqeq
      simpa [baseChangePullbackLift, baseChangePullbackSnd,
        baseChangePullbackViewedIso, baseChangeTestSection, z'] using hleft)

/-- Restriction retains the original étale projection on the actual representing scheme. -/
theorem baseChangePresheafMap_etale {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G}
    (hη : (MorphismProperty.over (@Etale)).presheaf η) :
    (MorphismProperty.over (@Etale)).presheaf (Functor.whiskerLeft (Over.map g).op η) := by
  apply MorphismProperty.relative.of_exists
  intro T α
  exact ⟨baseChangePullback g hη.rep α, baseChangePullbackFst g hη.rep α,
    baseChangePullbackSnd g hη.rep α, baseChangePullback_isPullback g hη.rep α,
    hη.property_snd (baseChangeTestSection g α)⟩

/-- The new atlas scheme is the actual native scheme pullback of the original atlas. -/
private def baseChangeAtlas {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S') : Over S :=
  (Over.pullback g).obj F.atlas.choose

/-- The actual restricted original atlas map, with the native representable-domain comparison. -/
private def baseChangeAtlasMap {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S') :
    yoneda.obj (baseChangeAtlas g F) ⟶ baseChangePresheaf g F.functorOfPoints :=
  (baseChangePresheafYonedaIso g F.atlas.choose).inv ≫
    Functor.whiskerLeft (Over.map g).op F.atlas.choose_spec.choose

/-- Restricting a represented étale map `h_{X'} ⟶ G` and transporting along
`j^{-1} h_{X'} ≅ h_{X'_S}` retains the original represented pullbacks and étale projections. -/
theorem baseChangePresheafYonedaMap_etale {S S' : Scheme.{u}} (g : S ⟶ S') {X' : Over S'}
    {G : (Over S')ᵒᵖ ⥤ Type u} {η : yoneda.obj X' ⟶ G}
    (hη : (MorphismProperty.over (@Etale)).presheaf η) :
    (MorphismProperty.over (@Etale)).presheaf
      ((baseChangePresheafYonedaIso g X').inv ≫ Functor.whiskerLeft (Over.map g).op η) := by
  exact ((MorphismProperty.over (@Etale)).presheaf).comp_mem _ _
    (((MorphismProperty.over (@Etale)).presheaf).of_isIso _)
    (baseChangePresheafMap_etale g hη)

/-- Original represented étale atlas projections survive restriction and its explicit domain isomorphism. -/
private theorem baseChangeAtlas_etale {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S') :
    (MorphismProperty.over (@Etale)).presheaf (baseChangeAtlasMap g F) :=
  baseChangePresheafYonedaMap_etale g F.atlas.choose_spec.choose_spec.1

/-- Restriction and the representable pullback comparison preserve local lifts. -/
theorem baseChangePresheafYonedaMap_locallySurjective {S S' : Scheme.{u}} (g : S ⟶ S')
    {J : GrothendieckTopology Scheme.{u}}
    {X : Over S'} {G : (Over S')ᵒᵖ ⥤ Type u} {η : yoneda.obj X ⟶ G}
    (hη : Presheaf.IsLocallySurjective (J.over S') η) :
    Presheaf.IsLocallySurjective (J.over S)
      ((baseChangePresheafYonedaIso g X).inv ≫ Functor.whiskerLeft (Over.map g).op η) := by
  letI := hη
  constructor
  intro V s
  rw [GrothendieckTopology.mem_over_iff]
  have hcover := Presheaf.imageSieve_mem (J.over S')
    η s
  rw [GrothendieckTopology.mem_over_iff] at hcover
  refine J.superset_covering ?_ hcover
  intro W f hf
  rw [Sieve.overEquiv_iff] at hf ⊢
  rcases hf with ⟨z, hz⟩
  let V₀ : Over S := Over.mk (f ≫ V.hom)
  refine ⟨(Over.mapPullbackAdj g).homEquiv V₀ X z, ?_⟩
  change η.app _
    (((Over.mapPullbackAdj g).homEquiv V₀ X).symm
      ((Over.mapPullbackAdj g).homEquiv V₀ X z)) = _
  rw [Equiv.symm_apply_apply]
  exact hz

/-- Pulling the original local atlas lifts back gives local lifts of the specified atlas map. -/
private theorem baseChangeAtlas_locallySurjective {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : AlgebraicSpace S') :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (baseChangeAtlasMap g F) :=
  baseChangePresheafYonedaMap_locallySurjective g F.atlas.choose_spec.choose_spec.2

/-- The original pair of sections on the test scheme viewed over the old base. -/
private def baseChangeDiagonalPair {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S')
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g F.functorOfPoints ⨯
      baseChangePresheaf g F.functorOfPoints) :
    yoneda.obj ((Over.map g).obj T) ⟶ F.functorOfPoints ⨯ F.functorOfPoints := by
  let x : (baseChangePresheaf g F.functorOfPoints).obj (op T) := yonedaEquiv (α ≫ prod.fst)
  let y : (baseChangePresheaf g F.functorOfPoints).obj (op T) := yonedaEquiv (α ≫ prod.snd)
  exact prod.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y)

/-- The restricted pair uses its actual product section, with no chosen product-comparison witness. -/
private def baseChangeDiagonalTest {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S')
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g F.functorOfPoints ⨯
      baseChangePresheaf g F.functorOfPoints) :
    yoneda.obj T ⟶ baseChangePresheaf g (F.functorOfPoints ⨯ F.functorOfPoints) := by
  let x : (F.functorOfPoints ⨯ F.functorOfPoints).obj (op ((Over.map g).obj T)) :=
    yonedaEquiv (baseChangeDiagonalPair g F α)
  exact yonedaEquiv.symm x

/-- The restricted diagonal has the actual rebased original diagonal model and its supplied limit lift. -/
private theorem baseChange_representableDiagonal {S S' : Scheme.{u}} (g : S ⟶ S')
    (F : AlgebraicSpace S') :
    yoneda.relativelyRepresentable (Limits.diag (baseChangePresheaf g F.functorOfPoints)) := by
  intro T α
  let β := baseChangeDiagonalTest g F α
  let h := F.representableDiagonal
  refine ⟨baseChangePullback g h β, baseChangePullbackSnd g h β,
    baseChangePullbackFst g h β, ?_⟩
  let K : ((Over S')ᵒᵖ ⥤ Type u) ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
    (Functor.whiskeringLeft _ _ _).obj (Over.map g).op
  let e := PreservesLimitPair.iso K F.functorOfPoints F.functorOfPoints
  refine (baseChangePullback_isPullback g h β).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_ ?_
  · simp
  · simp
  · apply prod.hom_ext <;>
      simp [e, PreservesLimitPair.iso_hom, prodComparison, K, Limits.diag,
        ← Functor.whiskerLeft_comp, Functor.whiskerLeft_id']
  · apply prod.hom_ext <;> apply yonedaEquiv.injective <;>
      simp [β, e, PreservesLimitPair.iso_hom, prodComparison, K,
        baseChangeDiagonalTest, baseChangeDiagonalPair, yonedaEquiv_comp, baseChangePresheaf]
    all_goals rw [← yonedaEquiv_comp]; simp

/-- Restriction of the functor of points of an algebraic space is an fppf sheaf
with representable diagonal and a representable étale locally-surjective atlas. -/
theorem baseChange_spec {S S' : Scheme.{u}} (g : S ⟶ S') (F' : AlgebraicSpace S') :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (baseChangePresheaf g F'.functorOfPoints) ∧
      yoneda.relativelyRepresentable (Limits.diag (baseChangePresheaf g F'.functorOfPoints)) ∧
        ∃ (U : Over S) (p : yoneda.obj U ⟶ (baseChangePresheaf g F'.functorOfPoints)),
          (MorphismProperty.over (@Etale)).presheaf p ∧
            Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p := by
  exact ⟨isSheaf_baseChangePresheaf g F'.functorOfPoints F'.isSheaf,
    baseChange_representableDiagonal g F', baseChangeAtlas g F', baseChangeAtlasMap g F',
    baseChangeAtlas_etale g F', baseChangeAtlas_locallySurjective g F'⟩

/-- Pull an algebraic space back along a base-scheme morphism by restricting its
functor of points. -/
def baseChange {S S' : Scheme.{u}} (g : S ⟶ S') (F' : AlgebraicSpace S') :
    AlgebraicSpace S :=
  ofFunctor (baseChangePresheaf g F'.functorOfPoints) (baseChange_spec g F').1
    (baseChange_spec g F').2.1 (baseChange_spec g F').2.2

/-- The functor of points of `baseChange g F'` is restriction of the functor of points of
`F'` along `Over.map g`. -/
@[simp]
theorem baseChange_functorOfPoints {S S' : Scheme.{u}} (g : S ⟶ S')
    (F' : AlgebraicSpace S') :
    (baseChange g F').functorOfPoints = baseChangePresheaf g F'.functorOfPoints := rfl

/-- Restriction evaluates a presheaf on the test scheme viewed over the original base. -/
theorem baseChangePresheaf_obj {S S' : Scheme.{u}} (g : S ⟶ S')
    (F' : (Over S')ᵒᵖ ⥤ Type u) (T : Over S) :
    (baseChangePresheaf g F').obj (op T) = F'.obj (op ((Over.map g).obj T)) := rfl

/-- The inverse image of a sheaf along `j = Over.map g` evaluates by applying `Over.map g` to
the slice object. -/
theorem overMapPullback_obj_obj {S S' : Scheme.{u}} (g : S ⟶ S')
    (F' : Sheaf (Scheme.fppfTopology.over S') (Type u)) (T : Over S) :
    ((Scheme.fppfTopology.overMapPullback (Type u) g).obj F').obj.obj (op T) =
      F'.obj.obj (op ((Over.map g).obj T)) := rfl

end AlgebraicGeometry.AlgebraicSpace
