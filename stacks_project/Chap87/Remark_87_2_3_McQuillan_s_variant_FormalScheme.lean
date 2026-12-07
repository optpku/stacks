module

public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan
public import stacks_project.Chap87.«87_2_0_2_FormalScheme»
public import stacks_project.Chap87.Remark_87_2_3_McQuillan_s_variant_Spf

@[expose] public section

universe u

open AlgebraicGeometry

#check (McQuillan.FormalScheme.ofSpf :
  ∀ (A : TopCommRingCat.{u}), TopologicalRing.IsWeaklyAdmissibleRing A →
    McQuillan.FormalScheme.{u})

#check (McQuillan.FormalScheme.ofSpf_toLocallyTopologicallyRingedSpace :
  ∀ (A : TopCommRingCat.{u}) (hA : TopologicalRing.IsWeaklyAdmissibleRing A),
    (McQuillan.FormalScheme.ofSpf A hA).toLocallyTopologicallyRingedSpace =
      McQuillan.spf A hA)
