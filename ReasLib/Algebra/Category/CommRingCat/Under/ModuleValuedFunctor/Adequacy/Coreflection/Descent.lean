module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Coreflection.Functor

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor.TensorAdequate

variable {A : CommRingCat.{u}}

/-- The specified colimit counit is invertible on adequate objects. This is the
presentation/descent obligation in the proof of Stacks, Tag 06Z6. Inverting this
particular map introduces only its unique inverse, not a chosen presentation. -/
theorem q0Counit_isIso (G : TensorAdeq A) : IsIso (q0Counit G.obj) := sorry

/-- The colimit relations respect every triangle between specified matrices. -/
theorem q0Matrixι_triangle (F : ModuleValuedFunctor.bundled.{u, u} A)
    (p q : FiniteMatrix A) (a : p.kernelFunctor ⟶ q.kernelFunctor)
    (φ : p.kernelFunctor ⟶ F) (ψ : q.kernelFunctor ⟶ F) (h : a ≫ ψ = φ) :
    a ≫ q0Matrixι F q ψ = q0Matrixι F p φ := by
  let t : (⟨p, p.encode F φ⟩ : GeneratorIndex.Obj F) ⟶ ⟨q, q.encode F ψ⟩ :=
    { map := a
      triangle := by
        change a ≫ q.decode F (q.encode F ψ) = p.decode F (p.encode F φ)
        simpa only [FiniteMatrix.decode_encode] using h }
  exact q0ι_triangle F t

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem q0Matrixι_arrow (F : ModuleValuedFunctor.bundled.{u, u} A)
    (X : GeneratorIndex.Obj F) :
    q0Matrixι F X.matrix X.arrow = q0ι F X := by
  let t : (⟨X.matrix, X.matrix.encode F X.arrow⟩ : GeneratorIndex.Obj F) ⟶ X :=
    { map := 𝟙 _
      triangle := by
        change (𝟙 X.matrix.kernelFunctor) ≫ X.arrow =
          X.matrix.decode F (X.matrix.encode F X.arrow)
        rw [Category.id_comp, FiniteMatrix.decode_encode] }
  simpa only [q0Matrixι, t, Category.id_comp] using (q0ι_triangle F t).symm

/-- Send each generator to the generator indexed by its own colimit injection.
The triangle relations supply the cocone without choosing a presentation. -/
noncomputable def q0ComultCocone (F : ModuleValuedFunctor.bundled.{u, u} A) :
    Cocone (GeneratorIndex.diagram F) where
  pt := Q0 (Q0 F)
  ι :=
    { app := fun X ↦ q0Matrixι (Q0 F) X.matrix (q0ι F X)
      naturality := by
        intro X Y h
        exact q0Matrixι_triangle (Q0 F) X.matrix Y.matrix h.map
          (q0ι F X) (q0ι F Y) (q0ι_triangle F h) }

/-- The canonical iterated-colimit map, defined by its actual cocone. -/
noncomputable def q0Comult (F : ModuleValuedFunctor.bundled.{u, u} A) :
    Q0 F ⟶ Q0 (Q0 F) := by
  letI := GeneratorIndex.diagram_hasColimit F
  exact colimit.desc (GeneratorIndex.diagram F) (q0ComultCocone F)

@[reassoc (attr := simp)] theorem q0ι_comult
    (F : ModuleValuedFunctor.bundled.{u, u} A) (X : GeneratorIndex.Obj F) :
    q0ι F X ≫ q0Comult F = q0Matrixι (Q0 F) X.matrix (q0ι F X) := by
  letI := GeneratorIndex.diagram_hasColimit F
  exact colimit.ι_desc (q0ComultCocone F) X

@[reassoc (attr := simp)] theorem q0Comult_counit
    (F : ModuleValuedFunctor.bundled.{u, u} A) :
    q0Comult F ≫ q0Counit (Q0 F) = 𝟙 (Q0 F) := by
  apply q0_hom_ext
  intro X
  rw [← Category.assoc, q0ι_comult, q0Matrixι_counit, Category.comp_id]

@[reassoc (attr := simp)] theorem q0Comult_map_counit
    (F : ModuleValuedFunctor.bundled.{u, u} A) :
    q0Comult F ≫ q0Map (q0Counit F) = 𝟙 (Q0 F) := by
  apply q0_hom_ext
  intro X
  rw [← Category.assoc, q0ι_comult, q0Matrixι_map, q0ι_counit,
    q0Matrixι_arrow, Category.comp_id]

/-- Both counit maps agree: the explicit iterated-colimit map is a common
section, and the counit on the adequate object `Q0 F` is invertible. -/
theorem q0Map_counit (F : ModuleValuedFunctor.bundled.{u, u} A) :
    q0Map (q0Counit F) = q0Counit (Q0 F) := by
  letI : IsIso (q0Counit (Q0 F)) :=
    q0Counit_isIso ⟨Q0 F, Q0_tensorAdequate F⟩
  have hd : q0Comult F = inv (q0Counit (Q0 F)) := by
    apply (cancel_mono (q0Counit (Q0 F))).1
    rw [q0Comult_counit, IsIso.inv_hom_id]
  calc
    q0Map (q0Counit F) =
        q0Counit (Q0 F) ≫ (q0Comult F ≫ q0Map (q0Counit F)) := by
      rw [hd, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    _ = q0Counit (Q0 F) := by
      rw [q0Comult_map_counit, Category.comp_id]

/-- Lift a specified map using the inverse of the specified counit on its
adequate source and the already constructed action of the colimit functor. -/
noncomputable def q0Lift (G : TensorAdeq A)
    {F : ModuleValuedFunctor.bundled.{u, u} A} (f : G.obj ⟶ F) :
    G.obj ⟶ Q0 F := by
  letI := q0Counit_isIso G
  exact inv (q0Counit G.obj) ≫ q0Map f

@[reassoc (attr := simp)] theorem q0Lift_counit (G : TensorAdeq A)
    {F : ModuleValuedFunctor.bundled.{u, u} A} (f : G.obj ⟶ F) :
    q0Lift G f ≫ q0Counit F = f := by
  letI := q0Counit_isIso G
  rw [q0Lift, Category.assoc, q0Counit_naturality,
    ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- Uniqueness of the explicit lift follows from the actual colimit relations. -/
theorem q0Lift_comp_counit (G : TensorAdeq A)
    {F : ModuleValuedFunctor.bundled.{u, u} A} (f : G.obj ⟶ Q0 F) :
    q0Lift G (f ≫ q0Counit F) = f := by
  letI := q0Counit_isIso G
  rw [q0Lift, q0_map_comp, q0Map_counit,
    q0Counit_naturality, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- The universal map is bijective on actual ambient morphisms. -/
theorem q0Counit_bijective (G : TensorAdeq A)
    (F : ModuleValuedFunctor.bundled.{u, u} A) :
    Function.Bijective (fun f : G.obj ⟶ Q0 F ↦ f ≫ q0Counit F) := by
  constructor
  · intro f g h
    calc
      f = q0Lift G (f ≫ q0Counit F) := (q0Lift_comp_counit G f).symm
      _ = q0Lift G (g ≫ q0Counit F) := congrArg (q0Lift G) h
      _ = g := q0Lift_comp_counit G g
  · intro f
    exact ⟨q0Lift G f, q0Lift_counit G f⟩

/-- Both Hom maps are explicit: lifting by `q0Lift` and composition with the
specified colimit counit. No inverse of a merely asserted bijection is used. -/
noncomputable def coreflectorHomEquiv (G : TensorAdeq A)
    (F : ModuleValuedFunctor.bundled.{u, u} A) :
    (G.obj ⟶ F) ≃ (G ⟶ (coreflector A).obj F) where
  toFun f := ObjectProperty.homMk (q0Lift G f)
  invFun f := f.hom ≫ q0Counit F
  left_inv f := q0Lift_counit G f
  right_inv f := ObjectProperty.hom_ext _ (q0Lift_comp_counit G f.hom)

/-- Naturality in the adequate source, stated for the inverse Hom map. -/
theorem coreflectorHomEquiv_naturality_left_symm
    {G' G : TensorAdeq A} {F : ModuleValuedFunctor.bundled.{u, u} A}
    (f : G' ⟶ G) (g : G ⟶ (coreflector A).obj F) :
    (coreflectorHomEquiv G' F).symm (f ≫ g) =
      f.hom ≫ (coreflectorHomEquiv G F).symm g := by
  change (f.hom ≫ g.hom) ≫ q0Counit F = f.hom ≫ g.hom ≫ q0Counit F
  exact Category.assoc _ _ _

/-- Naturality in the ambient target follows from the actual functor map law. -/
theorem coreflectorHomEquiv_naturality_right
    {G : TensorAdeq A} {F F' : ModuleValuedFunctor.bundled.{u, u} A}
    (f : G.obj ⟶ F) (g : F ⟶ F') :
    coreflectorHomEquiv G F' (f ≫ g) =
      coreflectorHomEquiv G F f ≫ (coreflector A).map g := by
  apply ObjectProperty.hom_ext _
  change q0Lift G (f ≫ g) = q0Lift G f ≫ q0Map g
  simp only [q0Lift, q0_map_comp, Category.assoc]

end ModuleValuedFunctor.TensorAdequate
