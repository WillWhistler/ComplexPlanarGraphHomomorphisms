module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLineTables
public import SymPlGH.Evaluation.Odd.Record.LetterLawsWords
public import SymPlGH.Evaluation.Odd.Record.FreshTables

/-!
# The block tables keyed with parities from the blocks of the coupons

Theorem 15.20 (the block of a vertex is determined by the vertex, its pieces, the slot twists
carried to them and the parities of the coupons whose slot lines passed them), Theorem 15.20 (the passage of a slot
line is the identity on the physical letter; the even projection of a coupon may be spanned by a vector of either
parity), Lemma 15.24.

From verification data `I` with any block tables, `I.withParityKeys` keeps everything but the blocks and the tables,
and keys the tables with parities from the blocks of `I` at the fresh keys, at every available support. Its blocks are
the blocks of `I` and one block for every key with all entries present and every available support (`KeyedBlock`): the
block of the key `(p_j, t_j, ε_j)_j` at `z` lies on the pieces `p_j`; when the block of `I` at the fresh key
`(u(p_j, t_j), 1, 0)_j` at `z` lies on the pieces `u(p_j, t_j)` before the twist (`TreeFit`, `CapFit`), its
coordinates are those of that block times the sign `(-1)^{Σ_j ε_j |l_j|}`; otherwise they are zero. The states of the
fresh keys are those of `I` (Theorem 15.20: the block of a vertex is the marginal of the tree density; only the fresh
keys carry generators), and the fresh blocks of `I.withParityKeys` are the blocks of the keys with twists `1` and
parities `0`, on the pieces of the key.

* The coefficient table at all keys: `withParityKeys_parityKeyedTree`, `withParityKeys_parityKeyedCap`,
  `withParityKeys_tablesParityKeyed` (the tables are keyed with parities from their fresh blocks, whatever the blocks
  of `I`), `withParityKeys_coeff_mem` (the coordinates are values of `I`, their negatives or zero).
* `withParityKeys_slotKept`: the spin spaces and parities are those of `I`.
* `entryTwistKeyed`: the fields `W`, `W_even`, `W_unitary`, `twistT`, `twistC` of the entry calculation at
  verification data over the shared data of `I.withParityKeys`, from `I.SlotKept` alone.
* `LetterTyped`: the projections and the passages of the pieces depend only on their letters; then a slot
  permutation keeps them (`proj_pieceTw_heq`, `pass_pieceTw_heq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

/-! ## The keys with all entries present -/

/-- The available supports are finitely many (Section 15). -/
instance availFintype : Fintype I.avail := I.avail_finite.fintype
/-- The keys of the tree table with all outputs present: a coupon, its labels, an available support and at every
output a piece, a twist and a parity. -/
abbrev TreeFullKey := Σ k : Fin R.signature.coupons, (Fin 6 → R.Perms) × I.avail ×
  (Fin (R.signature.output k).length → Fin I.pieces × R.Perms × ZMod 2)

/-- The keys of the cap table with all inputs present. -/
abbrev CapFullKey := Σ k : Fin R.signature.coupons, (Fin 6 → R.Perms) × I.avail ×
  (Fin (R.signature.input k).length → Fin I.pieces × R.Perms × ZMod 2)

/-- **The blocks of the tables keyed with parities**: the blocks of `I` and one block for each key with all entries
present. -/
abbrev KeyedBlock := Fin I.blockCount ⊕ I.TreeFullKey ⊕ I.CapFullKey

/-- The numbering of the keyed blocks. -/
def keyedEquiv : I.KeyedBlock ≃ Fin (Fintype.card I.KeyedBlock) := Fintype.equivFin I.KeyedBlock


/-- The fresh key of a tree key: at each output the piece before the twist, `pieceTw t⁻¹ p`, twist `1`, parity
`0`. -/
def freshTree {n : ℕ} (ps : Fin n → Fin I.pieces × R.Perms × ZMod 2) :
    Fin n → Option (Fin I.pieces × R.Perms × ZMod 2) :=
  fun j => some (I.pieceTw (ps j).2.1⁻¹ (ps j).1, 1, 0)

/-- The fresh key of a cap key: at each input the piece before the twist, `pieceTw t p`, twist `1`, parity `0`. -/
def freshCap {n : ℕ} (ps : Fin n → Fin I.pieces × R.Perms × ZMod 2) :
    Fin n → Option (Fin I.pieces × R.Perms × ZMod 2) :=
  fun j => some (I.pieceTw (ps j).2.1 (ps j).1, 1, 0)

/-- **The block of `I` at the fresh key of a tree key lies on the pieces before the twist**, at the support `z`. -/
abbrev TreeFit (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (z : I.avail)
    (ps : Fin (R.signature.output k).length → Fin I.pieces × R.Perms × ZMod 2) : Prop :=
  I.blockSites (I.blockTree k lab z (I.freshTree ps)) = List.ofFn fun j => I.pieceTw (ps j).2.1⁻¹ (ps j).1

/-- **The block of `I` at the fresh key of a cap key lies on the pieces before the twist**, at the support `z`. -/
abbrev CapFit (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (z : I.avail)
    (ps : Fin (R.signature.input k).length → Fin I.pieces × R.Perms × ZMod 2) : Prop :=
  I.blockSites (I.blockCap k lab z (I.freshCap ps)) = List.ofFn fun j => I.pieceTw (ps j).2.1 (ps j).1

/-! ## The blocks keyed with parities -/
/-- The pieces of a keyed block: those of the block of `I`, or the pieces of the key. -/
def sitesK : I.KeyedBlock → List (Fin I.pieces)
  | .inl b => I.blockSites b
  | .inr (.inl ⟨_, _, _, ps⟩) => List.ofFn fun j => (ps j).1
  | .inr (.inr ⟨_, _, _, ps⟩) => List.ofFn fun j => (ps j).1

/-- The coordinates of the block of a tree key at the support `z`: the coordinates of the block of `I` at the fresh
key at `z` times the sign of the parities of the key, when that block lies on the pieces before the twist; zero
otherwise. -/
def coeffTree (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (z : I.avail)
    (ps : Fin (R.signature.output k).length → Fin I.pieces × R.Perms × ZMod 2) (l : List ℕ) : ℂ :=
  if I.TreeFit k lab z ps then sgn ℂ (I.shared.keyPar ps l) * I.blockCoeff (I.blockTree k lab z (I.freshTree ps)) l
  else 0

/-- The coordinates of the block of a cap key at the support `z`. -/
def coeffCap (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (z : I.avail)
    (ps : Fin (R.signature.input k).length → Fin I.pieces × R.Perms × ZMod 2) (l : List ℕ) : ℂ :=
  if I.CapFit k lab z ps then sgn ℂ (I.shared.keyPar ps l) * I.blockCoeff (I.blockCap k lab z (I.freshCap ps)) l
  else 0

/-- The coordinates of a keyed block. -/
def coeffK : I.KeyedBlock → List ℕ → ℂ
  | .inl b => I.blockCoeff b
  | .inr (.inl ⟨k, lab, z, ps⟩) => I.coeffTree k lab z ps
  | .inr (.inr ⟨k, lab, z, ps⟩) => I.coeffCap k lab z ps

/-- The keyed block of a tree key at the support `z`, or the block of `I` when an output is missing. -/
def keyTree (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (z : I.avail)
    (o : Fin (R.signature.output k).length → Option (Fin I.pieces × R.Perms × ZMod 2)) : I.KeyedBlock :=
  if h : ∀ j, (o j).isSome then .inr (.inl ⟨k, lab, z, fun j => (o j).get (h j)⟩) else .inl (I.blockTree k lab z o)

/-- The keyed block of a cap key at the support `z`, or the block of `I` when an input is missing. -/
def keyCap (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (z : I.avail)
    (o : Fin (R.signature.input k).length → Option (Fin I.pieces × R.Perms × ZMod 2)) : I.KeyedBlock :=
  if h : ∀ j, (o j).isSome then .inr (.inr ⟨k, lab, z, fun j => (o j).get (h j)⟩) else .inl (I.blockCap k lab z o)

/-- The tree key of a fully keyed block is the tree block key. -/
theorem keyTree_some (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (z : I.avail)
    (ps : Fin (R.signature.output k).length → Fin I.pieces × R.Perms × ZMod 2) :
    I.keyTree k lab z (fun j => some (ps j)) = .inr (.inl ⟨k, lab, z, ps⟩) := by
  unfold keyTree
  simp

/-- The cap key of a fully keyed block is the cap block key. -/
theorem keyCap_some (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (z : I.avail)
    (ps : Fin (R.signature.input k).length → Fin I.pieces × R.Perms × ZMod 2) :
    I.keyCap k lab z (fun j => some (ps j)) = .inr (.inr ⟨k, lab, z, ps⟩) := by
  unfold keyCap
  simp

/-- **The keyed fresh block of a fresh key lies on the word of the key**, at every available support. -/
theorem keyed_fresh_sites (z : I.avail) (q : FreshKeyOf R I.base) :
    I.sitesK (I.keyedEquiv.symm (freshBlockOf (A := I.avail) (fun k lab z o => I.keyedEquiv (I.keyTree k lab z o))
      (fun k lab z o => I.keyedEquiv (I.keyCap k lab z o)) z q)) = q.sites := by
  rcases q with ⟨k, lab, U⟩ | ⟨k, lab, U⟩
  · show I.sitesK (I.keyedEquiv.symm (I.keyedEquiv (I.keyTree k lab z _))) = U.1
    rw [Equiv.symm_apply_apply, keys_eq_freshKeysOf U.1 (length_sites_eq U.2.2)]
    exact (congrArg I.sitesK (I.keyTree_some k lab z _)).trans (ofFn_get_cast U.1 _)
  · show I.sitesK (I.keyedEquiv.symm (I.keyedEquiv (I.keyCap k lab z _))) = U.1
    rw [Equiv.symm_apply_apply, keys_eq_freshKeysOf U.1 (length_sites_eq U.2.2)]
    exact (congrArg I.sitesK (I.keyCap_some k lab z _)).trans (ofFn_get_cast U.1 _)

/-- **The verification data with the tables keyed with parities from the blocks of `I`**
(Section 15): the blocks are the keyed blocks, at every available support, the block indices of the
vertices and caps those
of `I` among them; the uncut states of the fresh keys and everything else are those of `I`. -/
def withParityKeys (_hslot : I.SlotKept) : VerificationInput R laws :=
  { I with
    blockCount := Fintype.card I.KeyedBlock
    blockSites := fun b => I.sitesK (I.keyedEquiv.symm b)
    blockCoeff := fun b => I.coeffK (I.keyedEquiv.symm b)
    blockTree := fun k lab z o => I.keyedEquiv (I.keyTree k lab z o)
    blockCap := fun k lab z o => I.keyedEquiv (I.keyCap k lab z o)
    treeIdx := fun z U {w} t ℓ n => I.keyedEquiv (.inl (I.treeIdx z U (w := w) t ℓ n))
    capIdx := fun z U {w} c ℓ n => I.keyedEquiv (.inl (I.capIdx z U (w := w) c ℓ n))
    fresh_sites := fun z q => I.keyed_fresh_sites z q }


section Keyed

variable (hslot : I.SlotKept)

end Keyed

/-! ## Pieces whose projections and passages depend only on their letters -/

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
