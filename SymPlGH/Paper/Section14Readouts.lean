module

public import SymPlGH.Decision.Even.Open.Replay
public import SymPlGH.Decision.Even.Open.Opposite
public import SymPlGH.Decision.Even.Open.KitLaws

/-!
# Lemma 14.7(c): a readout that is passed, and the product of readouts

A readout of the side `s` (`false` the left side) of a wire system (a kit `Kt` with `KitLaws`) on a
string `Z` is a map `T : colour → assignment of Z → ℂ`, `T x ζ = k_x(ζ)`, that absorbs the passage
of its own colour (`OwnSquare`, `k_z ∘ P_{zx}[Z] = [x = z] k_x`) and lets the colour of the other
side slide (`OppSquareL` for the left side, `OppSquareR` for the right side): `IsReadout`.

* `isReadout_of_listed`, `isReadout_unit`: the listed readouts and the unit readout are readouts.
* `isReadout_passed`: Lemma 14.7(c), the readout `k^X` on `X^∨ Z X`,
  `k^X_z(λ ⊗ ζ ⊗ ξ) = Σ_x λ(P_{zx}[X] ξ) k_x(ζ)` (`stripVal`), for every string `X` of wire types.
* `isReadout_mul`: Lemma 14.7(c), the product `(k · k')_x(ζ ⊗ ζ') = k_x(ζ) k'_x(ζ')` on `Z Z'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Readouts

open SymPlGH.Decision.Even.Open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A readout of the side `s` of the kit on the string `w`. -/
def IsReadout (Kt : OpenKit) (s : Bool) (w : Word) (T : ℕ → List ℕ → ℂ) : Prop :=
  OwnSquare Kt.q Kt.dim (Kt.pass s) w T ∧
    (if s then OppSquareR Kt.q Kt.H Kt.dim (Kt.pass false) w T
      else OppSquareL Kt.q Kt.H Kt.dim (Kt.pass true) w T)

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}

/-- The listed readouts of a wire system are readouts. -/
theorem isReadout_of_listed (laws : KitLaws Kt letters decs) (s : Bool) {d : ℕ} (hd : d ∈ decs s) :
    IsReadout Kt s (Kt.decWord s d) (Kt.decEntry s d) := by
  refine ⟨laws.decOwn s d hd, ?_⟩
  cases s
  · exact laws.decOppL d hd
  · exact laws.decOppR d hd

/-- The unit readout `k = 1` on the empty string is a readout of either side. -/
theorem isReadout_unit (laws : KitLaws Kt letters decs) (s : Bool) :
    IsReadout Kt s [] (fun _ _ => 1) := by
  refine ⟨ownSquare_nil Kt.q Kt.dim (Kt.pass s), ?_⟩
  cases s
  · exact oppSquareL_nil laws.hadamard Kt.dim (Kt.pass true)
  · exact oppSquareR_nil laws.hadamard Kt.dim (Kt.pass false)

/-- **Lemma 14.7(c)** (a readout that is passed): for a readout `k` of the side `s` on a string
`Z` and a string `X` of wire types of the system, `k^X_z(λ ⊗ ζ ⊗ ξ) = Σ_x λ(P_{zx}[X] ξ) k_x(ζ)`
is a readout of the same side on `X^∨ Z X`. -/
theorem isReadout_passed (laws : KitLaws Kt letters decs) (s : Bool) {X Z : Word}
    (hX : MagicBlocks.OnWord letters X) {T : ℕ → List ℕ → ℂ} (hT : IsReadout Kt s Z T) :
    IsReadout Kt s (WordNode.dualWord X ++ (Z ++ X)) (stripVal Kt.q (Kt.pass s) X Z.length T) := by
  obtain ⟨own, opp⟩ := hT
  refine ⟨ownSquare_strip (laws.magic s) (laws.mate s) hX own, ?_⟩
  cases s
  · exact oppSquareL_strip laws.hadamard (laws.magic true) (laws.mate true) hX (laws.cube X hX) opp
  · exact oppSquareR_strip laws.hadamard (laws.magic false) (laws.mate false) hX (laws.cube X hX) opp

/-- **Lemma 14.7(c)** (the product of readouts): for readouts `k` on `Z` and `k'` on `Z'` of the
same side, `(k · k')_x(ζ ⊗ ζ') = k_x(ζ) k'_x(ζ')` is a readout of that side on `Z Z'`. -/
theorem isReadout_mul (laws : KitLaws Kt letters decs) (s : Bool) {Z Z' : Word}
    {T T' : ℕ → List ℕ → ℂ} (hT : IsReadout Kt s Z T) (hT' : IsReadout Kt s Z' T') :
    IsReadout Kt s (Z ++ Z') (fun p y => T p (y.take Z.length) * T' p (y.drop Z.length)) := by
  obtain ⟨own, opp⟩ := hT
  obtain ⟨own', opp'⟩ := hT'
  refine ⟨ownSquare_append own own', ?_⟩
  cases s
  · exact oppSquareL_append laws.hadamard (dim := Kt.dim) opp opp'
  · exact oppSquareR_append laws.hadamard (dim := Kt.dim) opp opp'

end SymPlGH.Paper.Readouts
