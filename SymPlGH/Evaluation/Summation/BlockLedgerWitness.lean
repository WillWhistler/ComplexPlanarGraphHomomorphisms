module

public import SymPlGH.Evaluation.Summation.BlockLedger

/-!
# The compressed ledger form on blocks with a support witness on blocks

See Theorem 12.10 (for a compressed program one can compute ratios and defer the conversion of the combined factor)
and Lemmas 14.36 and 14.37: there is a polynomial-time witness function for the support of `F` on the original slot
and position variables.

A record on codes with a ledger entry program, read on the blocks of the kinds of its variables (the slot images of
the labels, `blockGuardedProgram`), with its block records in one closed family and a support witness given on the
blocks, has a program for the field ledger of the correction times its sum (`exists_ledgerProgram_of_blockWitness`):
a Mal'tsev frame of the support of the block record is what the witness functions of Section 14 produce, the common
operations acting on slot images. A support witness on codes gives one on blocks (`isSupportWitness_blocks_of_codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.CaiChen SymPlGH.Statement PlanarCounting.Statement SymPlGH.TwoSorted
open scoped NumberField BigOperators

variable {Context : Type} (contextBits : BitEncoding Context)
variable {D q kinds : ℕ} (width : Fin kinds → ℕ)
  (decode : (κ : Fin kinds) → Fin D → Option (Fin (width κ) → Fin q))

local notation "KB" => listBitEncoding (finBitEncoding kinds)

variable (F : ExactFieldPresentation)
variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "PQ" => F.toMatrixValuePresentation q
local notation "KQ" => SymPlGH.Statement.Presentation.K (F.toMatrixValuePresentation q)
local notation "LE" => optionBitEncoding (scalarLedgerBits G k)

/-- **(for Lemma 14.38) in the compressed ledger form, on blocks of labels, with a support witness on blocks**
(for Lemma 14.38): a record on codes with a ledger entry program, read on the blocks of the kinds of
its variables, with every block record in one closed family with finitely many rays at every arity and a support
witness program of the block record, gives a program for the field ledger of the correction times the sum of the
record. -/
theorem exists_ledgerProgram_of_blockWitness [NumberField KQ] (alphabet_pos : 0 < q)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 KQ)))
    (embedding : ScalarLedger G k →* S.unit KQ) (faithful : Function.Injective embedding)
    (arity : Context → ℕ) (record : (x : Context) → (Fin (arity x) → Fin D) → KQ)
    (inj : ∀ κ a a' x, decode κ a = some x → decode κ a' = some x → a = a')
    (kindOf : (x : Context) → Fin (arity x) → Fin kinds)
    (kindProgram : Program Context (List (Fin kinds)) contextBits KB)
    (kindProgram_eq : ∀ x, kindProgram.run x = List.ofFn (kindOf x))
    (support : ∀ x z, record x z ≠ 0 → ∀ j, ∃ b, decode (kindOf x j) (z j) = some b)
    (family : ClosedRecordFamily PQ) (finite : ∀ n, (projectiveRay KQ '' family.functions n).Finite)
    (member : ∀ x, blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) (record x) ∈
      family.functions (∑ j, width (kindOf x j)))
    (default : Fin D)
    (blockWitness : Program Context (List Unit × List (List (Fin q))) contextBits
      (physicalTypeSearchSourceEncoding q))
    (blockWitness_sound : ∀ x, IsSupportWitness F
      (blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) (record x)) (blockWitness.run x))
    (entry : Program (RecordEntryQuery Context D) (Option (ScalarLedger G k))
      (recordEntryQueryBits contextBits) LE)
    (entry_eq : ∀ x (z : Fin (arity x) → Fin D),
      probeCoordinateValue ((S.unit KQ).subtype.comp embedding) (entry.run (x, List.ofFn z)) = record x z)
    (correction : Program Context (ScalarLedger G k) contextBits (scalarLedgerBits G k)) :
    ∃ ledger : Program Context (FieldLedgerValue PQ k) contextBits ((PQ).fieldLedgerValueBits k),
      ∀ x, FieldLedgerValue.denote PQ (fun j => (embedding (ledgerUnitGenerator j)).val) (ledger.run x) =
        ((embedding (correction.run x)).val : KQ) * ∑ z, record x z := by
  classical
  let evaluate := (S.unit KQ).subtype.comp embedding
  let guarded := blockGuardedProgram contextBits width decode kindProgram entry none default
  let value : Context → List (Fin q) → KQ := fun x a => probeCoordinateValue evaluate (guarded.run (x, a))
  let blockArity : Context → ℕ := fun x => ∑ j, width (kindOf x j)
  have valueOfFn : ∀ x (t : Fin (blockArity x) → Fin q), value x (List.ofFn t) =
      blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) (record x) t := fun x t =>
    blockGuardedProgram_ofFn contextBits width decode (kindOf x) none (probeCoordinateValue evaluate) rfl
      inj kindProgram x (kindProgram_eq x) entry (record x) (entry_eq x) default t
  have valueFun : ∀ x, (fun t : Fin (blockArity x) → Fin q => value x (List.ofFn t)) =
      blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) (record x) :=
    fun x => funext (valueOfFn x)
  have blockSound : ∀ x, IsSupportWitness F (fun t : Fin (blockArity x) → Fin q => value x (List.ofFn t))
      (blockWitness.run x) := fun x => by
    rw [valueFun x]
    exact blockWitness_sound x
  by_cases inhabited : Nonempty Context
  · obtain ⟨op, malTsev, preserves, pairs⟩ := family.exists_commonMalTsev PQ (finite (q * q))
    obtain ⟨ledger, represents⟩ := exists_compressedNativeRecordSumProgram F contextBits S embedding faithful
      blockArity family finite ⟨0, alphabet_pos⟩ inhabited.some op malTsev preserves pairs guarded blockWitness
      value (fun _ _ => rfl) (fun x => by rw [valueFun x]; exact member x)
      (fun x a ne => by
        change probeCoordinateValue evaluate (guarded.run (x, a)) = 0
        rw [blockGuardedProgram_of_length_ne contextBits width decode (kindOf x) kindProgram entry none default x
          (kindProgram_eq x) a ne]
        rfl)
      (fun x => (blockSound x).arity) (fun x row mem =>
        ((blockSound x).rowLengths row mem).trans (blockSound x).arity.symm)
      (fun x => malTsevFrame_ofFn_cast (relation := fun list => value x list ≠ 0)
        (frame := fun list => list ∈ (blockWitness.run x).2) (blockSound x).arity.symm (blockSound x).frame)
      correction
    refine ⟨ledger, fun x => (represents x).trans ?_⟩
    congr 1
    rw [valueFun x]
    exact sum_blockRecord (fun j => inj (kindOf x j)) (record x) (support x)
  · exact ⟨constant contextBits _ (0, 0), fun x => absurd ⟨x⟩ inhabited⟩

end SymPlGH.Evaluation.Summation
