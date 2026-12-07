module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement

/-!
# Functorial maps of the displayed cell resolution

A map of input complexes sends each actual cell pair `(x, y)` to the corresponding pair of
images. Native free-module maps, biproduct maps and colimit maps then give all the resolution
maps. No compatible map is chosen from an existence or lifting theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe w uC vC

namespace PresheafOfModules.CellReplacement

variable {C : Type uC} [Category.{vC} C] {R : Cᵒᵖ ⥤ RingCat.{w}}
variable {F F' K K' : Complex R} {φ : F ⟶ K} {ψ : F' ⟶ K'}

/-- The image of a cell still has its specified boundary after a commuting augmentation square. -/
theorem cellMap_dx (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ)
    (n : ℤ) (U : Cᵒᵖ) (c : Cell φ n U) :
    (K'.d n (n + 1)).app U ((g.f n).app U c.x) =
      (ψ.f (n + 1)).app U ((f.f (n + 1)).app U c.y) := by
  have hg := ConcreteCategory.congr_hom
    (congrArg (fun h => h.app U) (g.comm n (n + 1))) c.x
  have hs := ConcreteCategory.congr_hom
    (congrArg (fun h : F ⟶ K' => (h.f (n + 1)).app U) comm) c.y
  change (K'.d n (n + 1)).app U ((g.f n).app U c.x) =
    (g.f (n + 1)).app U ((K.d n (n + 1)).app U c.x) at hg
  rw [hg, c.dx]
  exact hs

/-- A complex map carries the old cell's cycle coordinate to a cycle. -/
theorem cellMap_dy (f : F ⟶ F') (n : ℤ) (U : Cᵒᵖ) (c : Cell φ n U) :
    (F'.d (n + 1) ((n + 1) + 1)).app U ((f.f (n + 1)).app U c.y) = 0 := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun h => h.app U) (f.comm (n + 1) ((n + 1) + 1))) c.y
  change (F'.d (n + 1) ((n + 1) + 1)).app U ((f.f (n + 1)).app U c.y) =
    (f.f ((n + 1) + 1)).app U ((F.d (n + 1) ((n + 1) + 1)).app U c.y) at h
  rw [h, c.dy, map_zero]

/-- The actual coordinate map on local cells. -/
def cellMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ)
    (n : ℤ) (U : Cᵒᵖ) (c : Cell φ n U) : Cell ψ n U where
  x := (g.f n).app U c.x
  y := (f.f (n + 1)).app U c.y
  dx := cellMap_dx f g comm n U c
  dy := cellMap_dy f n U c

/-- Coordinate maps commute with the original presheaf restrictions. -/
def cellsMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    cells φ n ⟶ cells ψ n where
  app U := ↾cellMap f g comm n U
  naturality := by
    intro U V a
    ext c
    change cellMap f g comm n V (restrictCell φ n a c) =
      restrictCell ψ n a (cellMap f g comm n U c)
    dsimp only [cellMap, restrictCell]
    congr 1 <;> simp only [naturality_apply]

/-- Identity squares act identically on the literal cell coordinates. -/
theorem cellsMap_id (φ : F ⟶ K) (n : ℤ) :
    cellsMap (𝟙 F) (𝟙 K) (by simp) n = 𝟙 (cells φ n) := by
  ext U c
  change cellMap (𝟙 F) (𝟙 K) (by simp) n U c = c
  cases c
  simp [cellMap]

/-- Composing squares composes their coordinate maps. -/
theorem cellsMap_comp {F'' K'' : Complex R} {χ : F'' ⟶ K''}
    (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ)
    (f' : F' ⟶ F'') (g' : K' ⟶ K'') (comm' : ψ ≫ g' = f' ≫ χ) (n : ℤ) :
    cellsMap (f ≫ f') (g ≫ g')
      (by rw [← Category.assoc, comm, Category.assoc, comm', ← Category.assoc]) n =
      cellsMap f g comm n ≫ cellsMap f' g' comm' n := by
  ext U c
  rfl

/-- Extend the specified coordinate map on free generators. -/
def freeCellsMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    freeCells φ n ⟶ freeCells ψ n :=
  (PresheafOfModules.free R).map (cellsMap f g comm n)

/-- Free extension retains the first cell coordinate. -/
theorem freeCellsMap_evaluateX (f : F ⟶ F') (g : K ⟶ K')
    (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    freeCellsMap f g comm n ≫ evaluateX ψ n = evaluateX φ n ≫ g.f n := by
  ext U : 1
  apply ModuleCat.free_hom_ext
  intro c
  change (ModuleCat.freeDesc _)
    ((ModuleCat.free (R.obj U)).map ((cellsMap f g comm n).app U) (ModuleCat.freeMk c)) =
      (g.f n).app U (ModuleCat.freeDesc _ (ModuleCat.freeMk c))
  rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  rfl

/-- Free extension retains the cycle coordinate. -/
theorem freeCellsMap_evaluateY (f : F ⟶ F') (g : K ⟶ K')
    (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    freeCellsMap f g comm n ≫ evaluateY ψ n = evaluateY φ n ≫ f.f (n + 1) := by
  ext U : 1
  apply ModuleCat.free_hom_ext
  intro c
  change (ModuleCat.freeDesc _)
    ((ModuleCat.free (R.obj U)).map ((cellsMap f g comm n).app U) (ModuleCat.freeMk c)) =
      (f.f (n + 1)).app U (ModuleCat.freeDesc _ (ModuleCat.freeMk c))
  rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  rfl

/-- The map on the enlarged term is the actual map on the two biproduct summands. -/
def nextTermMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) (n : ℤ) :
    nextTerm φ n ⟶ nextTerm ψ n :=
  biprod.map (f.f n) (freeCellsMap f g comm n)

/-- These biproduct maps commute with the differential that sends new generators into old cells. -/
theorem nextMap_comm (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ)
    (i j : ℤ) :
    (nextComplex φ).d i j ≫ nextTermMap f g comm j =
      nextTermMap f g comm i ≫ (nextComplex ψ).d i j := by
  by_cases hij : i + 1 = j
  · subst j
    dsimp only [nextComplex]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    dsimp only [nextDifferential, nextTermMap, nextTerm]
    apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc, biprod.inl_map_assoc, Category.assoc,
        biprod.inl_map, biprod.inl_desc]
      exact ((reassoc_of% (f.comm i (i + 1))) biprod.inl).symm
    · simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, Category.assoc,
        biprod.inl_map, biprod.inr_desc]
      exact ((reassoc_of% (freeCellsMap_evaluateY f g comm i)) biprod.inl).symm
  · rw [(nextComplex φ).shape i j hij, (nextComplex ψ).shape i j hij]
    simp

/-- The actual map of attached-cell complexes. -/
def nextMap (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) :
    nextComplex φ ⟶ nextComplex ψ where
  f := nextTermMap f g comm
  comm' := fun i j _ ↦ (nextMap_comm f g comm i j).symm

/-- Cell maps retain the specified augmentation square. -/
theorem nextMap_augmentation (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ) :
    nextMap f g comm ≫ nextAugmentation ψ = nextAugmentation φ ≫ g := by
  ext n : 1
  change nextTermMap f g comm n ≫ biprod.desc (ψ.f n) (evaluateX ψ n) =
    biprod.desc (φ.f n) (evaluateX φ n) ≫ g.f n
  dsimp only [nextTermMap, nextTerm]
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc, biprod.inl_desc_assoc, Category.assoc, biprod.inl_desc]
    exact (congrArg (fun h : F ⟶ K' => h.f n) comm).symm
  · simp only [biprod.inr_map_assoc, biprod.inr_desc_assoc, Category.assoc, biprod.inr_desc]
    exact freeCellsMap_evaluateX f g comm n

/-- The attached complex map of the identity square is the identity. -/
theorem nextMap_id (φ : F ⟶ K) :
    nextMap (𝟙 F) (𝟙 K) (by simp) = 𝟙 (nextComplex φ) := by
  ext n : 1
  change biprod.map (𝟙 _) ((PresheafOfModules.free R).map
    (cellsMap (𝟙 F) (𝟙 K) _ n)) = 𝟙 _
  rw [cellsMap_id, CategoryTheory.Functor.map_id]
  apply biprod.hom_ext' <;> simp

/-- Attaching free cells preserves composition of augmentation squares. -/
theorem nextMap_comp {F'' K'' : Complex R} {χ : F'' ⟶ K''}
    (f : F ⟶ F') (g : K ⟶ K') (comm : φ ≫ g = f ≫ ψ)
    (f' : F' ⟶ F'') (g' : K' ⟶ K'') (comm' : ψ ≫ g' = f' ≫ χ) :
    nextMap (f ≫ f') (g ≫ g')
      (by rw [← Category.assoc, comm, Category.assoc, comm', ← Category.assoc]) =
      nextMap f g comm ≫ nextMap f' g' comm' := by
  ext n : 1
  change biprod.map (f.f n ≫ f'.f n)
    ((PresheafOfModules.free R).map (cellsMap (f ≫ f') (g ≫ g') _ n)) =
      biprod.map (f.f n) ((PresheafOfModules.free R).map (cellsMap f g comm n)) ≫
        biprod.map (f'.f n) ((PresheafOfModules.free R).map (cellsMap f' g' comm' n))
  rw [cellsMap_comp f g comm f' g' comm', CategoryTheory.Functor.map_comp]
  apply biprod.hom_ext' <;> simp [Category.assoc]

/-- A map of stages stores its actual complex map and augmentation square. -/
structure StageMap (g : K ⟶ K') (s : Stage K) (t : Stage K') where
  hom : s.complex ⟶ t.complex
  comm : hom ≫ t.augmentation = s.augmentation ≫ g

/-- The next stage map is induced by the actual old-stage and input maps. -/
def StageMap.next {g : K ⟶ K'} {s : Stage K} {t : Stage K'} (f : StageMap g s t) :
    StageMap g s.next t.next where
  hom := nextMap f.hom g f.comm.symm
  comm := nextMap_augmentation f.hom g f.comm.symm

/-- The zero seed stage carries the zero map to the corresponding zero seed. -/
def seedMap (g : K ⟶ K') : StageMap g (seed K) (seed K') where
  hom := 0
  comm := by simp [seed]

/-- Maps of all stages are defined recursively, in step with the displayed tower. -/
def stageMorphism (g : K ⟶ K') : (n : ℕ) → StageMap g (stage K n) (stage K' n)
  | 0 => seedMap g
  | n + 1 => (stageMorphism g n).next

/-- Recursive stage maps preserve identities. -/
theorem stageMorphism_id (K : Complex R) (n : ℕ) :
    (stageMorphism (𝟙 K) n).hom = 𝟙 (stage K n).complex := by
  induction n with
  | zero => simp [stageMorphism, seedMap, stage, seed]
  | succ n ih =>
    change nextMap (stageMorphism (𝟙 K) n).hom (𝟙 K) _ =
      𝟙 (nextComplex (stage K n).augmentation)
    simpa only [ih] using nextMap_id (stage K n).augmentation

/-- Recursive stage maps preserve composition. -/
theorem stageMorphism_comp {K'' : Complex R} (g : K ⟶ K') (h : K' ⟶ K'') (n : ℕ) :
    (stageMorphism (g ≫ h) n).hom =
      (stageMorphism g n).hom ≫ (stageMorphism h n).hom := by
  induction n with
  | zero => simp [stageMorphism, seedMap]
  | succ n ih =>
    change nextMap (stageMorphism (g ≫ h) n).hom (g ≫ h) _ =
      nextMap (stageMorphism g n).hom g _ ≫ nextMap (stageMorphism h n).hom h _
    simpa only [ih] using nextMap_comp (stageMorphism g n).hom g
      (stageMorphism g n).comm.symm (stageMorphism h n).hom h (stageMorphism h n).comm.symm

/-- The actual stage maps commute with old-summand transition inclusions. -/
theorem stageMorphism_transition (g : K ⟶ K') (n : ℕ) :
    transition K n ≫ (stageMorphism g (n + 1)).hom =
      (stageMorphism g n).hom ≫ transition K' n := by
  ext i : 1
  exact biprod.inl_map _ _

/-- The recursive stage maps commute with every map of the attaching diagrams. -/
theorem diagramMap_naturality (g : K ⟶ K') (i j : ℕ) (a : i ⟶ j) :
    (diagram K).map a ≫ (stageMorphism g j).hom =
      (stageMorphism g i).hom ≫ (diagram K').map a := by
  exact (NatTrans.ofSequence (F := diagram K) (G := diagram K')
    (fun n ↦ (stageMorphism g n).hom) (fun n ↦ by
      simpa only [diagram, Functor.ofSequence_map_homOfLE_succ] using
        stageMorphism_transition g n)).naturality a

/-- The actual natural transformation between the two attaching diagrams. -/
def diagramMap (g : K ⟶ K') : diagram K ⟶ diagram K' where
  app n := (stageMorphism g n).hom
  naturality := diagramMap_naturality g

/-- The replacement map is induced by the original stage maps on the colimit. -/
def replacementMap (g : K ⟶ K') : replacement K ⟶ replacement K' :=
  colim.map (diagramMap g)

/-- The prescribed augmentation is natural in the input complex. -/
theorem replacementMap_augmentation (g : K ⟶ K') :
    replacementMap g ≫ augmentation K' = augmentation K ≫ g := by
  apply colimit.hom_ext
  intro n
  dsimp only [replacementMap]
  rw [← Category.assoc, colimit.ι_map, Category.assoc, stage_augmentation,
    ← Category.assoc, stage_augmentation]
  exact (stageMorphism g n).comm

/-- The displayed presheaf cell replacement acts on maps through their actual coordinates. -/
def functor : Complex R ⥤ Complex R where
  obj := replacement
  map := replacementMap
  map_id K := by
    change colim.map (diagramMap (𝟙 K)) = 𝟙 _
    have h : diagramMap (𝟙 K) = 𝟙 (diagram K) := by
      apply NatTrans.ext
      funext n
      exact stageMorphism_id K n
    rw [h, CategoryTheory.Functor.map_id]
  map_comp g h := by
    change colim.map (diagramMap (g ≫ h)) = colim.map (diagramMap g) ≫ colim.map (diagramMap h)
    have heq : diagramMap (g ≫ h) = diagramMap g ≫ diagramMap h := by
      apply NatTrans.ext
      funext n
      exact stageMorphism_comp g h n
    rw [heq, CategoryTheory.Functor.map_comp]

/-- The specified original augmentation, as a natural transformation. -/
def augmentationNatTrans : functor (R := R) ⟶ 𝟭 (Complex R) where
  app := augmentation
  naturality := fun _ _ f ↦ replacementMap_augmentation f

end PresheafOfModules.CellReplacement

namespace SheafOfModules.CellReplacement

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {K L : CochainComplex (SheafOfModules.{w} R) ℤ}

/-- The original map of underlying presheaf complexes. -/
def underlyingMap (f : K ⟶ L) : underlying K ⟶ underlying L :=
  ((SheafOfModules.forget R).mapHomologicalComplex (ComplexShape.up ℤ)).map f

/-- Its actual free-cell colimit map. -/
def presheafMap (f : K ⟶ L) : presheafModel K ⟶ presheafModel L :=
  PresheafOfModules.CellReplacement.replacementMap (underlyingMap f)

/-- Sheafification of the specified replacement map in each degree. -/
def modelTermMap (f : K ⟶ L) (n : ℤ) : modelTerm K n ⟶ modelTerm L n :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).map ((presheafMap f).f n)

/-- The sheafified term maps commute with the actual model differentials. -/
theorem modelMap_comm (f : K ⟶ L) (i j : ℤ) :
    (model K).d i j ≫ modelTermMap f j = modelTermMap f i ≫ (model L).d i j := by
  by_cases hij : i + 1 = j
  · subst j
    dsimp only [model]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    dsimp only [modelDifferential, modelTermMap]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, (presheafMap f).comm]
  · rw [(model K).shape i j hij, (model L).shape i j hij]
    simp

/-- The actual map between global sheaf cell models. -/
def modelMap (f : K ⟶ L) : model K ⟶ model L where
  f := modelTermMap f
  comm' := fun i j _ ↦ (modelMap_comm f i j).symm

/-- The sheafified model maps retain the original augmentation square. -/
theorem modelMap_augmentation (f : K ⟶ L) :
    modelMap f ≫ augmentation L = augmentation K ≫ f := by
  ext n : 1
  exact ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right_square
    ((presheafMap f).f n) ((presheafAugmentation L).f n)
    ((presheafAugmentation K).f n) (f.f n)
    (congrArg (fun h => h.f n)
      (PresheafOfModules.CellReplacement.replacementMap_augmentation (underlyingMap f))))

/-- The concrete sheaf cell replacement functor. -/
def functor : CochainComplex (SheafOfModules.{w} R) ℤ ⥤
    CochainComplex (SheafOfModules.{w} R) ℤ where
  obj := model
  map := modelMap
  map_id K := by
    ext n : 1
    change (PresheafOfModules.sheafification (𝟙 R.obj)).map
      ((presheafMap (𝟙 K)).f n) = 𝟙 _
    have h : presheafMap (𝟙 K) = 𝟙 (presheafModel K) := by
      dsimp only [presheafMap, underlyingMap]
      rw [CategoryTheory.Functor.map_id]
      exact (PresheafOfModules.CellReplacement.functor (R := R.obj)).map_id _
    rw [h, HomologicalComplex.id_f, CategoryTheory.Functor.map_id]
  map_comp f g := by
    ext n : 1
    change (PresheafOfModules.sheafification (𝟙 R.obj)).map ((presheafMap (f ≫ g)).f n) =
      (PresheafOfModules.sheafification (𝟙 R.obj)).map ((presheafMap f).f n) ≫
        (PresheafOfModules.sheafification (𝟙 R.obj)).map ((presheafMap g).f n)
    have h : presheafMap (f ≫ g) = presheafMap f ≫ presheafMap g := by
      dsimp only [presheafMap, underlyingMap]
      rw [CategoryTheory.Functor.map_comp]
      exact (PresheafOfModules.CellReplacement.functor (R := R.obj)).map_comp _ _
    rw [h, HomologicalComplex.comp_f, CategoryTheory.Functor.map_comp]

/-- The original augmentation, as a natural transformation on complexes. -/
def augmentationNatTrans : functor (R := R) ⟶ 𝟭 (CochainComplex (SheafOfModules.{w} R) ℤ) where
  app := augmentation
  naturality := fun _ _ f ↦ modelMap_augmentation f

end SheafOfModules.CellReplacement
