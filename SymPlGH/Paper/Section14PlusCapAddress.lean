module

public import SymPlGH.Paper.Section14PlusCapPairLookup
public import SymPlGH.Paper.Section14PlusDiscFamilyTokProg

/-!
# The cap of a single leg, from the folded letter index

Only the compressed list of ports is scanned. Its prefix lengths locate
the port of the letter even when a port is empty. The leaves of the nested
caps preceding this port include the two trees of identities at each step.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run
  inProgram inProgram_run wordLens idxOfProgram idxOfProgram_run enumProgram enumProgram_run
  lengthProgram lengthProgram_run takeP takeP_run natProgram natProgram_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run subP subP_run)

/-- The first marked prefix ends at the port containing letter `j`. -/
def capPrefixMarks (ls : List ℕ) (j : ℕ) : List ℕ :=
  (List.range ls.length).map fun k => if j < (ls.take (k+1)).sum then 1 else 0

theorem c1CapLensSplit (ls : List ℕ) (j : ℕ) :
    let i := (capPrefixMarks ls j).idxOf 1
    (i,j - (ls.take i).sum) = lensSplit ls j := by
  induction ls generalizing j with
  | nil => simp [lensSplit, capPrefixMarks]
  | cons n ns ih =>
    dsimp only
    have he : capPrefixMarks (n :: ns) j =
        (if j < n then 1 else 0) ::
          ((List.range ns.length).map fun k => if j < n + (ns.take (k + 1)).sum then 1 else 0) := by
      simp [capPrefixMarks, List.range_succ_eq_map, Function.comp_def]
      intros; rfl
    rw [he, lensSplit]
    by_cases h : j < n
    · simp [h]
    · have htail : ((List.range ns.length).map fun k => if j < n + (ns.take (k + 1)).sum then 1 else 0) =
          capPrefixMarks ns (j - n) := by
        apply List.map_congr_left
        intro k _
        split <;> split <;> first | rfl | omega
      rw [htail, ite_eq_right h, ite_eq_right h, List.idxOf_cons_ne _ (by decide), List.take_succ_cons,
        List.sum_cons, ← Nat.sub_sub, ← ih]

/-- At a nonempty list of length `n`, the prefix of length `i` has
`n² - (n-i)²` preceding leaves. Past the last port the syntax stays on
that port. -/
def c1CapSlot (n i : ℕ) : ℕ :=
  let k := if i < n then n - i else 1
  n * n - k * k + (k - 1)

theorem c1CapSlot_eq (n i : ℕ) :
    c1CapSlot (n+2) (i+1) = (n+1) + (1 + (n+1)) + c1CapSlot (n+1) i := by
  let k := if i < n + 1 then n + 1 - i else 1
  have hk : k ≤ n+1 := by unfold k; split <;> omega
  have he := Nat.mul_le_mul hk hk
  have hi : (if i+1 < n+2 then n+2-(i+1) else 1) = k := by
    unfold k; split <;> split <;> omega
  unfold c1CapSlot
  simp only [hi]
  have hsq : (n+2)*(n+2) = (n+1)*(n+1) + ((n+1) + (1 + (n+1))) := by ring
  change (n+2)*(n+2) - k*k + (k-1) = (n+1) + (1+(n+1)) + ((n+1)*(n+1) - k*k + (k-1))
  omega

theorem c1CapSlot_capSlotBase {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ (ps : List (ℕ × Bool)) (i : ℕ), c1CapSlot ps.length i = capSlotBase Cat ws ps i
  | [], _ => by simp [c1CapSlot, capSlotBase]
  | [_], i => by cases i <;> simp [c1CapSlot, capSlotBase]
  | p :: q :: qs, i => by
    have hl : leafCount (Cat.idPorts ws (dualPorts (q::qs))) = qs.length + 1 := by
      rw [capGroup_idcount Cat ws _ (by simp [dualPorts])]
      simp [dualPorts]
    cases i with
    | zero => simp [c1CapSlot, capSlotBase, hl]
    | succ i =>
      rw [List.length_cons, List.length_cons, c1CapSlot_eq, capSlotBase, ← c1CapSlot_capSlotBase Cat ws (q::qs) i]
      simp only [capSlotHead, leafCount, hl, capGroup_idcount Cat ws (q::qs) (by simp), List.length_cons]


section Programs

variable {I : Type} {eI : BitEncoding I} (ls : Program I (List ℕ) eI LNB)
    (n i j : Program I ℕ eI NB)

def c1CapFoldP : Program I ℕ eI NB :=
  ifProgram (ltP i n) (subP (subP n (natProgram 1)) i) (subP i n)

@[simp] theorem c1CapFoldP_run (x : I) :
    (c1CapFoldP n i).run x = c1CapFold (n.run x) (i.run x) := by
  simp [c1CapFoldP, c1CapFold, ifProgram_run, subP_run]

def c1CapSlotP : Program I ℕ eI NB :=
  let k := ifProgram (ltP i n) (subP n i) (natProgram 1)
  addP (subP (natMulProgram n n) (natMulProgram k k)) (subP k (natProgram 1))

@[simp] theorem c1CapSlotP_run (x : I) :
    (c1CapSlotP n i).run x = c1CapSlot (n.run x) (i.run x) := by
  simp [c1CapSlotP, c1CapSlot, ifProgram_run, natMulProgram_run, subP_run, addP_run]

def capPrefixMarksP : Program I (List ℕ) eI LNB :=
  let k := (projectFirst NB NB).comp (entProgram (eI := eI) (prodBitEncoding NB NB))
  let v := naturalListSum.comp (takeP (addP k (natProgram 1)) (inProgram ls))
  mapWithProgram (enumProgram ls) (ifProgram (ltP (inProgram j) v) (natProgram 1) (natProgram 0))

theorem capPrefixMarksP_run (x : I) :
    (capPrefixMarksP ls j).run x = capPrefixMarks (ls.run x) (j.run x) := by
  simp only [capPrefixMarksP, capPrefixMarks, mapWithProgram_run, enumProgram_run, ifProgram_run,
    ltP_run, Program.comp_run, addP_run, naturalListSum_run, takeP_run,
    projectFirst_run, natProgram_run, inProgram_run, entProgram_run, decide_eq_true_eq]
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range]

/-- The index of a port and the offset inside that port. -/
def capLensSplitP : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB) :=
  let k := idxOfProgram (natProgram 1) (capPrefixMarksP ls j)
  k.fanout (subP j (naturalListSum.comp (takeP k ls)))

theorem capLensSplitP_run (x : I) :
    (capLensSplitP ls j).run x = lensSplit (ls.run x) (j.run x) := by
  simp only [capLensSplitP, capPrefixMarksP_run, Program.fanout_run, Program.comp_run, idxOfProgram_run,
    subP_run, natProgram_run, naturalListSum_run, takeP_run]
  exact c1CapLensSplit _ _

end Programs

section Address
variable {I : Type} {eI : BitEncoding I} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    (lens : Program I (List ℕ) eI LNB) (isGroup : Program I Bool eI BB)
    (ps : Program I (List (ℕ × Bool)) eI RB) (o n i j : Program I ℕ eI NB)

def c1CapPortLensP : Program I (List ℕ) eI LNB :=
  mapWithProgram ps (getDP ((projectFirst NB BB).comp (entProgram PB)) (inProgram lens) 0)

theorem c1CapPortLensP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (c1CapPortLensP lens ps).run x = portLens (Cat.plusProgram ws) (ps.run x) := by
  simp only [c1CapPortLensP, mapWithProgram_run, getDP_run, inProgram_run, Program.comp_run,
    projectFirst_run, entProgram_run, hl, portLens, sLength_portWordAt]

def c1CapGroupLetterP : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB) :=
  let ij := capLensSplitP (c1CapPortLensP lens ps) j
  (addP o (c1CapSlotP (lengthProgram ps) ((projectFirst NB NB).comp ij))).fanout
    ((projectSecond NB NB).comp ij)

theorem c1CapGroupLetterP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (c1CapGroupLetterP lens ps o j).run x = c1CapGroupLetter Cat ws (ps.run x) (o.run x) (j.run x) := by
  simp only [c1CapGroupLetterP, Program.fanout_run, Program.comp_run, addP_run, capLensSplitP_run,
    c1CapPortLensP_run Cat ws lens ps x hl, projectFirst_run, projectSecond_run, c1CapSlotP_run,
    lengthProgram_run, c1CapSlot_capSlotBase Cat ws, c1CapGroupLetter]

/-- Address of a cap letter from the local input index, cap leaf base and half-width. -/
def c1CapAddressP : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB) :=
  let j := c1CapFoldP n i
  ifProgram isGroup (c1CapGroupLetterP lens ps o j) (o.fanout j)

theorem c1CapAddressP_run (x : I) (hl : lens.run x = wordLens (Cat.plusProgram ws)) :
    (c1CapAddressP lens isGroup ps o n i).run x =
      if isGroup.run x then
        c1CapGroupLetter Cat ws (ps.run x) (o.run x) (c1CapFold (n.run x) (i.run x))
      else (o.run x, c1CapFold (n.run x) (i.run x)) := by
  simp only [c1CapAddressP, ifProgram_run, c1CapGroupLetterP_run Cat ws lens ps o _ x hl,
    Program.fanout_run, c1CapFoldP_run]

end Address


end SymPlGH.Paper.Section14Record
