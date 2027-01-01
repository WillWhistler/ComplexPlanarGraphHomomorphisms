module

public import SymPlGH.Decision.Even.Open.Kit
public import SymPlGH.Decision.Even.Open.GrownOpp

/-!
# The laws of the kit of the open reduction

Section 42 (the checks of a passing certificate) and Lemma 14.7 (for a product of words the blocks are
`h^{XY}_{ji} = Σ_a h^X_{ai} ⊗ h^Y_{ja}`, and the cube and naturality equations concatenate by cancelling the
adjacent intermediate passages in the two squares; the host squares likewise): the open moves of Lemmas 14.8, 14.9
and 14.11 and Theorem 14.10
read the kit (`OpenKit`) only through these laws.

* the hosts are those of a Hadamard matrix with `q` colours, `q ≠ 0`;
* the passages of both strands through the listed letters are magic arrays with the mate law (the passage through the
  opposite orientation of a letter is the transposed passage);
* the decoders of each shore, over words of the listed letters, have their own squares for the passage of their own
  strand and their opposite squares for the passage of the other strand;
* every word of the listed letters has the source cube of the two passages at the crossing `s_1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The laws of the kit** (Lemma 14.7), for the listed letters `letters` and the decoders `decs s` of the shore
`s` (`false` the shore `L`). -/
structure KitLaws (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) : Prop where
  hadamard : Kt.H.IsHadamard
  q_ne : (Kt.q : ℂ) ≠ 0
  magic : ∀ s, MagicBlocks Kt.dim letters Kt.q (Kt.pass s)
  mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a
  decLetters : ∀ s, ∀ d ∈ decs s, ∀ x ∈ Kt.decWord s d, x.1 ∈ letters
  decOwn : ∀ s, ∀ d ∈ decs s, OwnSquare Kt.q Kt.dim (Kt.pass s) (Kt.decWord s d) (Kt.decEntry s d)
  decOppL : ∀ d ∈ decs false,
    OppSquareL Kt.q Kt.H Kt.dim (Kt.pass true) (Kt.decWord false d) (Kt.decEntry false d)
  decOppR : ∀ d ∈ decs true,
    OppSquareR Kt.q Kt.H Kt.dim (Kt.pass false) (Kt.decWord true d) (Kt.decEntry true d)
  cube : ∀ W : Word, (∀ x ∈ W, x.1 ∈ letters) →
    WordCube Kt.dim Kt.q (Kt.pass false) (Kt.pass true) W (sOne Kt.H) (sOne Kt.H)

end SymPlGH.Decision.Even.Open
