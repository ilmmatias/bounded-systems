module

public import BoundedSystem.CausalDiamonds

/-!
This module defines algebraic nets of local `StarSubalgebra`s inside `B.Alg`:

- `B.LocalNet ι`: an isotone family `region : ι → StarSubalgebra ℂ B.Alg`.
- Einstein locality (`IsEinsteinLocal`) via `algComplement`, `flipAut` transport `mapFlipAut`,
  and commutativity of every local subalgebra when `B.fwd = 0`.
-/

@[expose] public section

universe u

namespace BoundedSystem

structure LocalNet (B : BoundedSystem.{u}) (ι : Type*) [Preorder ι] where
  /-- Assignment of a local `StarSubalgebra` to each region index. -/
  region : ι → StarSubalgebra ℂ B.Alg
  /-- Isotony: larger regions carry larger local subalgebras. -/
  isotone : Monotone region

variable {B : BoundedSystem.{u}} {ι : Type*} [Preorder ι]

def LocalNet.IsEinsteinLocal (N : B.LocalNet ι) (sep : ι → ι → Prop) : Prop :=
  ∀ {i j : ι}, sep i j → (N.region i : Set B.Alg) ⊆ algComplement (N.region j : Set B.Alg)

noncomputable def LocalNet.mapFlipAut (N : B.LocalNet ι) : B.LocalNet ι where
  region i := (N.region i).map B.flipAut.toStarAlgHom
  isotone _ _ hle := StarSubalgebra.map_mono (N.isotone hle)

theorem LocalNet.commute_of_fwd_eq_zero (N : B.LocalNet ι)
    (hf : B.fwd = 0) (i : ι) (x y : N.region i) : Commute x y := by
  apply Subtype.ext
  exact B.commute_of_fwd_eq_zero hf x.1 y.1

end BoundedSystem
