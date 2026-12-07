# Proof debt: iterated module localization

The concrete maps `LocalizedModule.iteratedMkLinearMap` and
`LocalizedModule.iteratedToSup`, and the certificate-driven constructor
`LocalizedModule.iteratedToSupEquiv`, are fully defined and do not depend on project proof debt.

The following proposition-valued or equality declarations currently use `sorry`:

- `LocalizedModule.iteratedToSupEquiv_toLinearMap`;
- `LocalizedModule.iteratedToSupEquiv_apply`;
- `LocalizedModule.iteratedMk_isLocalizedModule`;
- `LocalizedModule.iteratedToSup_comp`;
- `LocalizedModule.iteratedToSup_apply_iteratedMk`;
- `LocalizedModule.iteratedToSup_bijective`.

No global `IsLocalizedModule` instance is registered from these declarations.  In particular,
concrete equivalence data requires an explicit bijectivity certificate; downstream code must not
use `iteratedToSup_bijective` to define data until that proof is completed.
