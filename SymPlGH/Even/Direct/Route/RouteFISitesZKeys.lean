module

public import SymPlGH.Even.Direct.Route.RouteFISitesZ
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtKeysSites

/-!
# The keys of the word tables of the island cores at the word subdivisions without letters

See Lemma 14.36 (at a word subdivision the strip coupons enter the fold through the diagonal of their
turns, not through letters of their keys).

The word subdivisions of the visited cores are listed with no letter and the first node as word
(`routeFISitesZP`). So no key of the segment of the word tables of the island cores has letters
(`routeFISitesZP_keys_m`, `routeFISitesZ_hm0`), the letters of every key are at most any length (`routeFISitesZ_hm`),
the word read at every key is a node of every program with a node (`routeFISitesZP_keys_jb`, `routeFISitesZ_hjb`), and
every statement about the letters of the keys holds (`coreKeys_letters_vacuous`): there are none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

/-- **Statements about the letters of the keys hold when no key has letters**: at every context, every key of the
list at a position and every letter index below the letters of that key (there is none). -/
theorem coreKeys_letters_vacuous {Ctx H G : Type} (K : Ctx → List (ℕ × H × G × ℕ))
    (h0 : ∀ x, ∀ a ∈ K x, a.2.2.2 = 0) (Q : (x : Ctx) → (i : ℕ) → i < (K x).length → ℕ → Prop) :
    ∀ x, ∀ i (hi : i < (K x).length), ∀ k < (K x)[i].2.2.2, Q x i hi k := by
  intro x i hi k hk
  rw [h0 x _ (List.getElem_mem hi)] at hk
  exact absurd hk (Nat.not_lt_zero k)

section Sites

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  {I : Type} (eI : BitEncoding I) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP leafLP : Program ℕ Bool NB BB)
  (islCP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)

set_option hygiene false in
/-- The encoding of the paired environments. -/
local notation "PB2" => prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)

variable {Ctx : Type} {eC : BitEncoding Ctx} (EP : Program Ctx (I × WEnvL Tb Gl R₀ H d) eC PB2)
  (coresP : Program (I × WEnvL Tb Gl R₀ H d) (List (ℕ × ℕ × ℕ × H)) PB2 (listBitEncoding (coreDataBits H)))

end Sites

end SymPlGH.Record.Direct
