module

public import Brocard.Reduction
public import Brocard.Height
public import Brocard.Growth
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge

/-! Discharge the spectral premise, then contradict the explicit growth
estimate for every n at or above the cutoff. -/

public section
set_option autoImplicit false
open scoped Nat
namespace Brocard
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem spectral_input : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

theorem large {n m : ℕ} (hn : 18000 ≤ n) : (2 * n)‼ + 1 ≠ m ^ 2 := by
  intro he
  obtain ⟨a,ha,hu⟩ := to_neighbors (by omega) he
  exact (growth hn hu).not_ge (neighbor_bound spectral_input ha rfl)

end Brocard
