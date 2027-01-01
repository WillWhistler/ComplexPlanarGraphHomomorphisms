module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombFold
public import SymPlGH.Evaluation.Odd.Record.HeightCapX

/-!
# The cap of the fold along combs

Lemma 15.24 (each saved coordinate table results from such elements by Gram conversion of polynomial
order, and all bit lengths are polynomial; each has polynomial dimension).

The record of a join with the extension `combX` (`joinValX_combX_snd`) is the record of its left child with one more
entry, the flags and coordinates that `OpJoin.opJoinProgram` computes from a part of the tables of the node; beside the
entries it stores the number of static keys, the number of candidates and the letter of the right child. A program has
polynomial output size, so the new entry has size polynomial in the size of the tables of the node
(`opJoin_size_le`). Along any tree the records therefore stay within explicit bounds in the sizes of the tables, of the
records of the leaves, of the static scheme lists and of the tree (`RecOK`, `recOK_evals`,
`combEBits_size_le_of_recOK`). With the bounds of the tables of `Height.tableSize_le_of_node` this gives the cap of the
fold with the extension `combX` (`Height.combX_cap`). A comb over a word of length `N` has `2N - 1` nodes
(`IsCombTree.size_add_one`) and its static data are those of `CombStatic` (`IsCombTree.staticOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace CombExt

variable {dP : ℕ} (P : Presentation dP) (conj : P.K →+* P.K) (c d np : ℕ)

local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
  P.bitEncoding))))
local notation "NL" => listBitEncoding natBitEncoding
local notation "HE" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding
  P.bitEncoding))

/-- **The flags and coordinates of `opJoinProgram` have size polynomial in the size of the tables.** -/
theorem opJoin_size_le : ∃ c₁ e₁ : ℕ, ∀ T : Tab P.K,
    (HE).size ((OpJoin.opJoinProgram P conj c).run (T, 0)) ≤ c₁ * (2 * (K5).size T + 2) ^ e₁ := by
  obtain ⟨c₁, e₁, h⟩ := (OpJoin.opJoinProgram P conj c).outputSize
  refine ⟨c₁, e₁, fun T => ?_⟩
  have hT : (HE).size ((OpJoin.opJoinProgram P conj c).run (T, 0)) ≤
      c₁ * ((OpJoin.opInBits P).size (T, 0) + 1) ^ e₁ := h (T, 0)
  have e : (OpJoin.opInBits P).size (T, 0) + 1 = 2 * (K5).size T + 2 := by
    simp only [OpJoin.opInBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize, Nat.size_zero]
  rw [e] at hT
  exact hT

/-- **The record of a join with the extension `combX`**: the number of static keys, the number of candidates and the
letter of the right child; the flags of the node; the entries of the left child followed by the flags and coordinates
computed from the tables of the node at the identity and the candidates. -/
theorem joinValX_combX_snd (conj₀ : P.K →+* P.K) (c₀ : ℕ) (sch : List (List Term))
    (vsch : List (List (VTerm P.K))) (tests : List ℕ) (gram : ℕ) (x₁ x₂ : NodeVal P.K × CombE P.K) :
    (joinValX conj₀ c₀ (combX P conj c d np) sch vsch tests gram x₁ x₂).2 =
      ((sch.length, x₁.2.2.1.length * d, x₂.2.1.2.2),
        ((OpJoin.opJoinProgram P conj c).run (((joinValXv conj₀ c₀ (combX P conj c d np) sch vsch tests gram
          x₁ x₂).1.drop sch.length).take (1 + x₁.2.2.1.length * d), 0)).1,
        x₁.2.2.2 ++ [(OpJoin.opJoinProgram P conj c).run (((joinValXv conj₀ c₀ (combX P conj c d np) sch vsch
          tests gram x₁ x₂).1.drop sch.length).take (1 + x₁.2.2.1.length * d), 0)]) := by
  simp only [joinValX, joinValXp, combX_postP_run]
  rfl

/-- **The tables of a join with an extension** are those of its schemes followed by the derived tables. -/
theorem joinValX_combX_fst (conj₀ : P.K →+* P.K) (c₀ : ℕ) (sch : List (List Term))
    (vsch : List (List (VTerm P.K))) (tests : List ℕ) (gram : ℕ) (x₁ x₂ : NodeVal P.K × CombE P.K) :
    (joinValX conj₀ c₀ (combX P conj c d np) sch vsch tests gram x₁ x₂).1.1 =
      (joinValXv conj₀ c₀ (combX P conj c d np) sch vsch tests gram x₁ x₂).1 ++
        (joinValXp conj₀ c₀ (combX P conj c d np) sch vsch tests gram x₁ x₂).1 := rfl

/-- A window of a list is a sublist of its extension. -/
theorem take_drop_sublist_append {α : Type} (l l' : List α) (k m : ℕ) : ((l.drop k).take m).Sublist (l ++ l') :=
  (List.take_sublist _ _).trans ((List.drop_sublist _ _).trans (List.sublist_append_left _ _))

/-- **The bounds of a record**: the binary sizes of its number of static keys, of its number of candidates and of its
letter at most `BL + BS`, `BL + (BL + BP) d` and `BL`; its flags of size at most `BL + BP`; at most `H` entries, each of
size at most `BL + BP`. -/
def RecOK (BS BL BP H : ℕ) (e : CombE P.K) : Prop :=
  Nat.size e.1.1 ≤ BL + BS ∧ Nat.size e.1.2.1 ≤ BL + (BL + BP) * d ∧ Nat.size e.1.2.2 ≤ BL ∧
    (NL).size e.2.1 ≤ BL + BP ∧ e.2.2.length ≤ H ∧ ∀ h ∈ e.2.2, (HE).size h ≤ BL + BP

variable {P d} in
/-- The record bound persists for larger heights. -/
theorem RecOK.mono {BS BL BP H H' : ℕ} {e : CombE P.K} (h : RecOK P d BS BL BP H e) (hH : H ≤ H') :
    RecOK P d BS BL BP H' e :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans hH, h.2.2.2.2.2⟩

/-- A record of size at most `BL` is within the bounds `RecOK` for every `H ≥ BL`. -/
theorem recOK_of_size {BS BL BP H : ℕ} {e : CombE P.K} (h : (combEBits P).size e ≤ BL) (hH : BL ≤ H) :
    RecOK P d BS BL BP H e := by
  simp only [combEBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize] at h
  have hl := length_le_listBitEncodingSize (prodBitEncoding NL (listBitEncoding (listBitEncoding P.bitEncoding)))
    e.2.2
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun x hx => ?_⟩
  have := bitEncoding_size_le_listBitEncoding_size_of_mem
    (prodBitEncoding NL (listBitEncoding (listBitEncoding P.bitEncoding))) _ _ hx
  omega

/-- **The size of a record within the bounds `RecOK`.** -/
theorem combEBits_size_le_of_recOK {BS BL BP H : ℕ} {e : CombE P.K} (h : RecOK P d BS BL BP H e) :
    (combEBits P).size e ≤ 2 * (2 * (BL + BS) + 1 + (2 * (BL + (BL + BP) * d) + 1 + BL)) + 1 +
      (2 * (BL + BP) + 1 + 2 * (H * (BL + BP + 1) + 1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hH := listBitEncoding_size_le (prodBitEncoding NL (listBitEncoding (listBitEncoding P.bitEncoding))) e.2.2
    (BL + BP) h6
  have hm : e.2.2.length * (BL + BP + 1) ≤ H * (BL + BP + 1) := Nat.mul_le_mul_right _ h5
  simp only [combEBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize]
  omega

/-- **The static data of a tree within bounds**: the records of its leaves of size at most `BL`, the static scheme
lists of its joins of length at most `BS`. -/
def StaticOK (BS BL : ℕ) : JVTreeX P.K (combX P conj c d np).E → Prop
  | .leaf _ e => (combEBits P).size e ≤ BL
  | .node sch _ _ _ l r => sch.length ≤ BS ∧ StaticOK BS BL l ∧ StaticOK BS BL r

/-- **The record of a join within bounds**: if the records of the children are within the bounds `RecOK` (the left
one with `H₁ < H` entries), the static scheme list has length at most `BS`, the tables of the node have size at most
`BT` and `opJoinProgram` maps tables of size at most `BT` to flags and coordinates of size at most `BP`, the record of
the join is within the bounds `RecOK` with `H` entries. -/
theorem recOK_join (conj₀ : P.K →+* P.K) (c₀ : ℕ) (sch : List (List Term)) (vsch : List (List (VTerm P.K)))
    (tests : List ℕ) (gram : ℕ) (x₁ x₂ : NodeVal P.K × CombE P.K) {BS BL BP BT H₁ H₂ H : ℕ}
    (hP : ∀ T : Tab P.K, (K5).size T ≤ BT → (HE).size ((OpJoin.opJoinProgram P conj c).run (T, 0)) ≤ BP)
    (h₁ : RecOK P d BS BL BP H₁ x₁.2) (h₂ : RecOK P d BS BL BP H₂ x₂.2) (hsch : sch.length ≤ BS) (hH : H₁ + 1 ≤ H)
    (hT : (K5).size (joinValX conj₀ c₀ (combX P conj c d np) sch vsch tests gram x₁ x₂).1.1 ≤ BT) :
    RecOK P d BS BL BP H (joinValX conj₀ c₀ (combX P conj c d np) sch vsch tests gram x₁ x₂).2 := by
  rw [joinValX_combX_fst] at hT
  rw [joinValX_combX_snd]
  simp only [RecOK]
  have hsub := listBitEncoding_size_le_of_sublist K4 (take_drop_sublist_append
    (joinValXv conj₀ c₀ (combX P conj c d np) sch vsch tests gram x₁ x₂).1
    (joinValXp conj₀ c₀ (combX P conj c d np) sch vsch tests gram x₁ x₂).1 sch.length (1 + x₁.2.2.1.length * d))
  have hσΓ := hP _ (hsub.trans hT)
  rw [prodBitEncoding_size] at hσΓ
  obtain ⟨-, -, -, hσ₁, hlen₁, hent₁⟩ := h₁
  obtain ⟨-, -, hb₂, -, -, -⟩ := h₂
  have hσlen := length_le_listBitEncodingSize natBitEncoding x₁.2.2.1
  have hsz : ∀ m : ℕ, Nat.size m ≤ m := fun m => Nat.size_le.mpr Nat.lt_two_pow_self
  have hmul : x₁.2.2.1.length * d ≤ (BL + BP) * d := Nat.mul_le_mul_right _ (hσlen.trans hσ₁)
  refine ⟨(hsz _).trans (hsch.trans (Nat.le_add_left _ _)), ((hsz _).trans hmul).trans (Nat.le_add_left _ _), hb₂,
    by omega, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]
    omega
  · intro h hh
    rcases List.mem_append.mp hh with hh | hh
    · exact hent₁ h hh
    · rw [List.mem_singleton.mp hh, prodBitEncoding_size]
      omega

/-- **The records of a tree with the extension `combX` within bounds** (Theorem 15.20): if the
static data of the tree are
within `(BS, BL)`, the tables of all values of the tree have size at most `BT`, and `opJoinProgram` maps tables of size
at most `BT` to flags and coordinates of size at most `BP`, then the records of the root and of all values of the tree
are within the bounds `RecOK` with `H = BL + size`. -/
theorem recOK_evals (conj₀ : P.K →+* P.K) (c₀ : ℕ) {BS BL BP BT : ℕ}
    (hP : ∀ T : Tab P.K, (K5).size T ≤ BT → (HE).size ((OpJoin.opJoinProgram P conj c).run (T, 0)) ≤ BP) :
    ∀ t : JVTreeX P.K (combX P conj c d np).E, StaticOK P conj c d np BS BL t →
      (∀ x ∈ t.evals conj₀ c₀ (combX P conj c d np), (K5).size x.1.1 ≤ BT) →
      RecOK P d BS BL BP (BL + t.size) (t.eval conj₀ c₀ (combX P conj c d np)).2 ∧
        ∀ x ∈ t.evals conj₀ c₀ (combX P conj c d np), RecOK P d BS BL BP (BL + t.size) x.2
  | .leaf x e, hS, _ => by
    have h : RecOK P d BS BL BP (BL + 1) e := recOK_of_size P d hS (Nat.le_add_right BL 1)
    refine ⟨h, fun y hy => ?_⟩
    simp only [JVTreeX.evals, List.mem_singleton] at hy
    rw [hy]
    exact h
  | .node sch vsch tests gram l r, hS, hT => by
    obtain ⟨hsch, hSl, hSr⟩ := hS
    have hTl : ∀ x ∈ l.evals conj₀ c₀ (combX P conj c d np), (K5).size x.1.1 ≤ BT := fun x hx =>
      hT x (by simp [JVTreeX.evals, hx])
    have hTr : ∀ x ∈ r.evals conj₀ c₀ (combX P conj c d np), (K5).size x.1.1 ≤ BT := fun x hx =>
      hT x (by simp [JVTreeX.evals, hx])
    obtain ⟨hl₀, hl⟩ := recOK_evals conj₀ c₀ hP l hSl hTl
    obtain ⟨hr₀, hr⟩ := recOK_evals conj₀ c₀ hP r hSr hTr
    have hsize : (JVTreeX.node sch vsch tests gram l r).size = l.size + r.size + 1 := rfl
    have hmem : joinValX conj₀ c₀ (combX P conj c d np) sch vsch tests gram (l.eval conj₀ c₀ (combX P conj c d np))
        (r.eval conj₀ c₀ (combX P conj c d np)) ∈
        (JVTreeX.node sch vsch tests gram l r).evals conj₀ c₀ (combX P conj c d np) := by
      simp [JVTreeX.evals]
    have hroot : RecOK P d BS BL BP (BL + (JVTreeX.node sch vsch tests gram l r).size)
        (joinValX conj₀ c₀ (combX P conj c d np) sch vsch tests gram (l.eval conj₀ c₀ (combX P conj c d np))
          (r.eval conj₀ c₀ (combX P conj c d np))).2 :=
      recOK_join P conj c d np conj₀ c₀ sch vsch tests gram _ _ hP hl₀ hr₀ hsch (by rw [hsize]; omega)
        (hT _ hmem)
    refine ⟨hroot, fun x hx => ?_⟩
    simp only [JVTreeX.evals, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact (hl x hx).mono (by rw [hsize]; omega)
    · exact (hr x hx).mono (by rw [hsize]; omega)
    · rw [hx]
      exact hroot

end CombExt

namespace Height

open VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end Height

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

end VerificationData

end SymPlGH.Evaluation.Odd.Record
