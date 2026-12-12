module

public import StarHeight.EarlyState

/-! Factor an episode action at the early product. -/

@[expose] public section
namespace StarHeight.EarlyState

abbrev EndMap (M : Type*) := Space M →ₗ[ZMod 2] Space M

structure Frame (M : Type*) where
  psi : M → EndMap M
  tail : EndMap M

variable {M : Type*}

def Frame.apply (F : Frame M) (m : M) (x : Space M) : Space M := F.tail (F.psi m x)

end StarHeight.EarlyState
