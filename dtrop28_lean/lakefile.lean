import Lake
open Lake DSL

package dtrop28_lean where
  moreLeanArgs := #["-DautoImplicit=false"]

@[default_target]
lean_lib DTrop28 where
  roots := #[`DTrop28]
