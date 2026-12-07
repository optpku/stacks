module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.CategoryTheory.Sites.Localization.Representable.BaseChange

@[expose] public section

/- Lemma 7.31.2 (04IU): for a continuous functor of sites `u : D ⥤ C`,
representable localization at `V` and at `u.obj V` identifies the inverse image
on every sheaf of the slice site with pullback along the canonical representable
base-change map. This is exactly the reusable base-change comparison owned by
ReasLib. -/
@[stacks 04IU] #check @CategoryTheory.GrothendieckTopology.RepresentableLocalization.sheafPullbackAtImage
