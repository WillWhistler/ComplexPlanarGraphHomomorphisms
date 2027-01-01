module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberProgram
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRoute

/-!
# The entries of the members of the canonical family computed by the program

See Section 15.

The words along the routing of a member, as lists of pairs (piece, class code), are the pairs of the letters and the
classes after each prefix of the exchanges (`getD_routeWords_member`); the routing ends at the pairs of the target word
and its class map (`swapsWord_pairs_member`). The copies read from the tables of the generators are the copies of the
exponent list (`seq_copyTab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinProg
open scoped BigOperators

namespace CombExt

variable {α β γ : Type}

/-- **Exchanges act on lists of pairs componentwise.** -/
theorem swapsWord_zip (A : List α) (B : List β) (hAB : A.length = B.length) (js : List ℕ) :
    swapsWord (A.zip B) js = (swapsWord A js).zip (swapsWord B js) := by
  have h1 : (swapsWord (A.zip B) js).map Prod.fst = swapsWord A js := by
    rw [map_swapsWord, List.map_fst_zip hAB.le]
  have h2 : (swapsWord (A.zip B) js).map Prod.snd = swapsWord B js := by
    rw [map_swapsWord, List.map_snd_zip hAB.ge]
  rw [← h1, ← h2, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

/-- Mapping a binary function over a zip of two lists of equal length is mapping over the index
range with default reads. -/
theorem map_zip_eq_range (A : List α) (B : List β) (hAB : A.length = B.length) (a₀ : α) (b₀ : β) (f : α → β → γ) :
    (A.zip B).map (fun p => f p.1 p.2) = (List.range A.length).map fun i => f (A.getD i a₀) (B.getD i b₀) := by
  apply List.ext_getElem
  · simp [hAB]
  · intro i h₁ h₂
    simp only [List.length_map, List.length_range] at h₂
    rw [List.getElem_map, List.getElem_zip, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ h₂, List.getD_eq_getElem _ _ (by omega)]

end CombExt

namespace CChain

variable {K : Type} [Field K] (d : ℕ) (hist : List (Entry K))

/-- The `j`-th copy iterate has length the length of `β` divided by `d ^ j`. -/
theorem length_copyIter (p : ℕ) (β ζ : List K) : ∀ j, (copyIter d hist p β ζ j).length = β.length / d ^ j
  | 0 => by simp [copyIter, copyInit]
  | j + 1 => by
    rw [copyIter, copyStep, List.length_map, List.length_range, length_copyIter p β ζ j, pow_succ,
      Nat.div_div_eq_div_mul]

/-- Every vector of the `(j+1)`-th copy iterate has length `nAt hist (p + j + 1)`. -/
theorem length_mem_copyIter (p : ℕ) (β ζ : List K) (j : ℕ) :
    ∀ v ∈ copyIter d hist p β ζ (j + 1), v.length = nAt hist (p + j + 1) := by
  intro v hv
  rw [copyIter, copyStep] at hv
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hv
  simp [vadd]

/-- **The coordinates after a copy of a nonempty word have the length of the level reached.** -/
theorem length_copyCoords (p r : ℕ) (β ζ : List K) (hd : 0 < d) (hr : 0 < r) (hβ : β.length = d ^ r) :
    (copyCoords d hist p r β ζ).length = nAt hist (p + r) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hlen : (copyIter d hist p β ζ (j + 1)).length = 1 := by
    rw [length_copyIter, hβ, Nat.div_self (Nat.pow_pos hd)]
  unfold copyCoords
  rw [List.getD_eq_getElem _ _ (by omega)]
  rw [length_mem_copyIter d hist p β ζ j _ (List.getElem_mem _), Nat.add_assoc]

/-- **The coordinates after copies of nonempty words have the length of the level reached.** -/
theorem length_copiesCoords (r : ℕ → ℕ) (β : ℕ → List K) (p₀ : ℕ) (ζ₀ : List K) (hd : 0 < d) :
    ∀ n, (∀ i < n + 1, 0 < r i) → (∀ i < n + 1, (β i).length = d ^ r i) →
      (copiesCoords d hist r β p₀ ζ₀ (n + 1)).length = nAt hist (lvl r p₀ (n + 1)) := by
  intro n hr hβ
  rw [copiesCoords, length_copyCoords d hist _ _ _ _ hd (hr n (by omega)) (hβ n (by omega))]
  rfl

end CChain

/-! ## The tables of the letters -/

section Tables

variable {K : Type} {P : ℕ} (d : ℕ)

/-- **The exchange table of a pair of letters**, laid out at the codes of the members (`CChain.tabEC`). -/
def etList [Zero K] (Etab : Fin P → Fin P → ℕ → ℕ → ℕ → ℕ → K) (α γ : Fin P) : List K :=
  (List.range ((d + 1) * (d + 1) * d * d)).map fun x =>
    Etab α γ (x / d / d / (d + 1) - 1) (x / d / d % (d + 1) - 1) (x / d % d) (x % d)

/-- **The exchange tables of all pairs of letters**, the pair `(α, γ)` at the index `α P + γ`. -/
def etTabOf [Zero K] (Etab : Fin P → Fin P → ℕ → ℕ → ℕ → ℕ → K) : List (List K) :=
  (List.range (P * P)).map fun x => if h : x / P < P ∧ x % P < P then etList d Etab ⟨x / P, h.1⟩ ⟨x % P, h.2⟩ else []

/-- The edge table read at the index of the pair `(α, γ)` is the edge list of that pair. -/
theorem getD_etTabOf [Zero K] (Etab : Fin P → Fin P → ℕ → ℕ → ℕ → ℕ → K) (α γ : Fin P) :
    (etTabOf d Etab).getD (α.val * P + γ.val) [] = etList d Etab α γ := by
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) α.isLt
  have hdiv : (α.val * P + γ.val) / P = α.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt γ.isLt, Nat.zero_add]
  have hmod : (α.val * P + γ.val) % P = γ.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt γ.isLt]
  have hlt : α.val * P + γ.val < P * P := by
    have := Nat.mul_le_mul_right P (Nat.succ_le_of_lt α.isLt)
    rw [Nat.succ_mul] at this
    have := γ.isLt
    omega
  rw [etTabOf, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range]
  have h : (α.val * P + γ.val) / P < P ∧ (α.val * P + γ.val) % P < P := by
    rw [hdiv, hmod]
    exact ⟨α.isLt, γ.isLt⟩
  rw [dite_eq_left h]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Reading the edge list of `(α, γ)` at shifted indices below `d` recovers the table entry `Etab α
γ g h h' g'`. -/
theorem tabEC_etList [Field K] (Etab : Fin P → Fin P → ℕ → ℕ → ℕ → ℕ → K) (α γ : Fin P) {g h h' g' : ℕ}
    (hg : g < d) (hh : h < d) (hh' : h' < d) (hg' : g' < d) :
    CChain.tabEC d (etList d Etab α γ) (g + 1) (h + 1) h' g' = Etab α γ g h h' g' := by
  have hd : 0 < d := by omega
  set B := (g + 1) * (d + 1) + (h + 1) with hB
  set A := B * d + h' with hA
  have hB' : B < (d + 1) * (d + 1) := by
    have := Nat.mul_le_mul_right (d + 1) (show g + 1 ≤ d by omega)
    rw [hB]
    nlinarith
  have hA' : A < (d + 1) * (d + 1) * d := by
    rw [hA]
    have := Nat.mul_le_mul_right d (show B + 1 ≤ (d + 1) * (d + 1) by omega)
    rw [Nat.succ_mul] at this
    omega
  have hx' : A * d + g' < (d + 1) * (d + 1) * d * d := by
    have := Nat.mul_le_mul_right d (show A + 1 ≤ (d + 1) * (d + 1) * d by omega)
    rw [Nat.succ_mul] at this
    omega
  have e1 : (A * d + g') % d = g' := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg']
  have e2 : (A * d + g') / d = A := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hg', Nat.zero_add]
  have e3 : A % d = h' := by rw [hA, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hh']
  have e4 : A / d = B := by
    rw [hA, Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hh', Nat.zero_add]
  have e5 : B % (d + 1) = h + 1 := by
    rw [hB, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have e6 : B / (d + 1) = g + 1 := by
    rw [hB, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  unfold CChain.tabEC etList
  rw [List.getD_eq_getElem _ _ (by simpa using hx'), List.getElem_map, List.getElem_range, e2, e1, e4, e3, e5, e6]
  rfl

/-- **The unit expansions of all letters**, the letter `b` at the index `b`. -/
def ueTabOf (ue : Fin P → List K) : List (List K) := (List.finRange P).map ue

/-- The unit table read at the index of `b` is the unit list of `b`. -/
theorem getD_ueTabOf (ue : Fin P → List K) (b : Fin P) : (ueTabOf ue).getD b.val [] = ue b := by
  rw [ueTabOf, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

end Tables

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : VerificationData R laws}
  {C : Type} [DecidableEq C] {letterOf : C → Fin W.pieces}

omit [DecidableEq C] in
/-- Copying generators is the repetition sequence of the generators along the exponents. -/
theorem copyList_eq_repSeq : ∀ (gs : List (W.ColouredGen C letterOf)) (ks : List ℕ), copyList gs ks = repSeq gs ks :=
  fun _ _ => rfl

/-! ## The combs of the words of a member -/

section Combs

variable {V : VerificationData R laws} {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b])
  (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (i₀ : Fam.ι) {C' : Type} [Fintype C'] [DecidableEq C']

open CombExt (pfx clsPfx clsPfx_refines)

end Combs

section Counts

variable [Fintype C] (gens : List (W.ColouredGen C letterOf)) (U : List (Fin W.pieces)) (cls : Fin U.length → C)
  (nb : (Fin gens.length → ℕ) × (C → Bool))
  (hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c) (code : C → ℕ)

include hc

end Counts

/-! ## The comb of the target word and the members whose class counts disagree -/

section TargetComb

variable {V : VerificationData R laws} {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b])
  (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (i₀ : Fam.ι) {C' : Type} [Fintype C'] [DecidableEq C']
  {letterOf' : C' → Fin V.pieces}

open CombExt (pfx clsPfx clsPfx_refines length_pfx)

/-- The state product with zero on the left is zero. -/
theorem sMul_zero_left (W : VerificationData R laws) (K : List (Fin W.pieces)) (y : W.St laws K) :
    W.sMul K 0 y = 0 := by
  have h := W.sMul_smul_left K 0 0 y
  rw [zero_smul, zero_smul] at h
  exact h

end TargetComb

end VerificationData

end SymPlGH.Evaluation.Odd.Record
