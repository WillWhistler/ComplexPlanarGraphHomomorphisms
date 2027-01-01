module

public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainTransferJoins
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpanIndex
public import SymPlGH.Paper.Section14RecordPlusRunsFlowSum

/-!
# The colour of a letter along its run (Lemma 14.40; Section 14.10, Lemma 14.47)

Every letter of the expansion with markers carries a letter of the datum (`leafLetterF`): the letter of its port, of
its local tensor, of its reader or of its selection. Whether that letter is a colour letter (`colAt`) is the same at the
two letters of every join (`colAt_runJoins`): a composite reads one word at the target of its first arm and at the
source of its second (the typing of the expansion with identities at the legs), a crossing continues every letter of
its source except the last into the same letter, and its last letter into a letter of the same colour bit (a colour
crossing keeps its colour letter, a transport keeps the colour bit, `PlusCatalogue.GoodTable`); a dual letter has the
colour bit of its letter. So the colour bit is constant on every run (`colAt_runLinked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner
open Classical

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The letter of the datum at the letter `j` of a leaf.** -/
def leafLetterF : CExpr P.R.signature → ℕ → Option (Fin P.R.letters)
  | .identity w, j => ((portWordAt (Cat.plusProgram ws) w)[j]?).map P.X.letterOf
  | .cup w, j => ((portWordAt (Cat.plusProgram ws) w)[j]?).map P.X.letterOf
  | .cap w, j => ((portWordAt (Cat.plusProgram ws) w)[j]?).map P.X.letterOf
  | .table _ s t, j => if j < (portWordAt (Cat.plusProgram ws) s).length then
        ((portWordAt (Cat.plusProgram ws) s)[j]?).map P.X.letterOf
      else ((portWordAt (Cat.plusProgram ws) t)[j - (portWordAt (Cat.plusProgram ws) s).length]?).map P.X.letterOf
  | .occ k, j => (P.R.signature.input k ++ P.R.signature.output k)[j]?
  | .read a, _ => some a
  | .select ls, j => (ls ++ ls)[j]?
  | _, _ => none

/-- A letter of the datum is a colour letter. -/
def colF (ℓ : Fin P.R.letters) : Bool := decide (colourW Cat ℓ = 1)

/-- **The colour bit at a letter** of the expression with the leaves `L`. -/
def colAt (L : List (ℕ × CExpr P.R.signature)) (x : ℕ × ℕ) : Bool :=
  match L.find? (fun e => e.1 == x.1) with
  | some e => ((leafLetterF Cat ws e.2 x.2).map (colF Cat)).getD false
  | none => false

/-! ## The slots and the joins -/

/-- **The colour facts of an expression** whose leaves lie in `L`, against a typing `U → V` of its counterpart with
identities at the legs: the lengths of its two sides, the colour bits of the letters read at its sides, and the
constancy of the colour bit along its joins. -/
def SlotsOK (L : List (ℕ × CExpr P.R.signature)) (c : CExpr P.R.signature) (o : ℕ) (U V : List (Fin P.R.letters)) :
    Prop :=
  (runSrc (Cat.plusProgram ws) c o).length = U.length ∧ (runTgt (Cat.plusProgram ws) c o).length = V.length ∧
    (∀ (k : ℕ) (x : ℕ × ℕ) (a : Bool), (runSrc (Cat.plusProgram ws) c o)[k]? = some (x, a) →
      ∃ ℓ, U[k]? = some ℓ ∧ colF Cat ℓ = colAt Cat ws L x) ∧
    (∀ (k : ℕ) (x : ℕ × ℕ) (a : Bool), (runTgt (Cat.plusProgram ws) c o)[k]? = some (x, a) →
      ∃ ℓ, V[k]? = some ℓ ∧ colF Cat ℓ = colAt Cat ws L x) ∧
    ∀ (x y : ℕ × ℕ) (φ : Bool), RunJoins (Cat.plusProgram ws) c o x y φ → colAt Cat ws L x = colAt Cat ws L y

variable {Cat ws}

theorem colAt_of_mem {L : List (ℕ × CExpr P.R.signature)} (hnd : (L.map Prod.fst).Nodup)
    {e : ℕ × CExpr P.R.signature} (he : e ∈ L) (j : ℕ) :
    colAt Cat ws L (e.1, j) = ((leafLetterF Cat ws e.2 j).map (colF Cat)).getD false := by
  unfold colAt
  cases hf : L.find? (fun e' => e'.1 == (e.1, j).1) with
  | none =>
      have := List.find?_eq_none.mp hf e he
      simp at this
  | some e' =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 : e'.1 = e.1 := by simpa using List.find?_some hf
      rw [List.inj_on_of_nodup_map hnd h1 he h2]

theorem slotsOK_comp {L : List (ℕ × CExpr P.R.signature)} {f g : CExpr P.R.signature} {o : ℕ}
    {U W V : List (Fin P.R.letters)} (hf : SlotsOK Cat ws L f o U W)
    (hg : SlotsOK Cat ws L g (o + leafCount f) W V) :
    SlotsOK Cat ws L (.comp f g) o U V := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨f1, g2, f3, g4, ?_⟩
  intro x y φ h
  rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
  · exact f5 x y φ h
  · exact g5 x y φ h
  · obtain ⟨ℓ, hℓ, e1⟩ := f4 k x a hx
    obtain ⟨ℓ', hℓ', e2⟩ := g3 k y b hy
    rw [hℓ] at hℓ'
    cases hℓ'
    rw [← e1, ← e2]

theorem slotsOK_tensor {L : List (ℕ × CExpr P.R.signature)} {f g : CExpr P.R.signature} {o : ℕ}
    {U₁ U₂ V₁ V₂ : List (Fin P.R.letters)} (hf : SlotsOK Cat ws L f o U₁ V₁)
    (hg : SlotsOK Cat ws L g (o + leafCount f) U₂ V₂) :
    SlotsOK Cat ws L (.tensor f g) o (U₁ ++ U₂) (V₁ ++ V₂) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨by simp [runSrc, f1, g1], by simp [runTgt, f2, g2], ?_, ?_, ?_⟩
  · intro k x a h
    simp only [runSrc] at h
    rcases Nat.lt_or_ge k (runSrc (Cat.plusProgram ws) f o).length with hk | hk
    · rw [List.getElem?_append_left hk] at h
      obtain ⟨ℓ, h1, h2⟩ := f3 k x a h
      exact ⟨ℓ, by rw [List.getElem?_append_left (by omega)]; exact h1, h2⟩
    · rw [List.getElem?_append_right hk] at h
      obtain ⟨ℓ, h1, h2⟩ := g3 _ x a h
      exact ⟨ℓ, by rw [List.getElem?_append_right (by omega), ← f1]; exact h1, h2⟩
  · intro k x a h
    simp only [runTgt] at h
    rcases Nat.lt_or_ge k (runTgt (Cat.plusProgram ws) f o).length with hk | hk
    · rw [List.getElem?_append_left hk] at h
      obtain ⟨ℓ, h1, h2⟩ := f4 k x a h
      exact ⟨ℓ, by rw [List.getElem?_append_left (by omega)]; exact h1, h2⟩
    · rw [List.getElem?_append_right hk] at h
      obtain ⟨ℓ, h1, h2⟩ := g4 _ x a h
      exact ⟨ℓ, by rw [List.getElem?_append_right (by omega), ← f2]; exact h1, h2⟩
  · intro x y φ h
    rcases h with h | h
    · exact f5 x y φ h
    · exact g5 x y φ h

variable (hinj : Cat.LettersApart)
include hinj

theorem colF_flip {a : Letter} (ha : a ∈ Cat.letters) :
    colF Cat (P.X.letterOf (a.1, !a.2)) = colF Cat (P.X.letterOf a) := by
  unfold colF
  rw [colourW_letter hinj (Cat.letters_dual a ha), colourW_letter hinj ha, isColour_flip]


/-! ## The leaves -/

section Leaves

variable {K : RecordKit} {r : Record} (hl : Cat.WordsListed r.program) {L : List (ℕ × CExpr P.R.signature)}
  (hnd : (L.map Prod.fst).Nodup)
include hl hnd

theorem port_listed (p : ℕ × Bool) : ∀ a ∈ portWordAt (Cat.plusProgram r.program) p, a ∈ Cat.letters := by
  intro a ha
  unfold portWordAt at ha
  split at ha
  · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact Cat.letters_dual b (hl _ b hb)
  · exact hl _ a ha

theorem slots_lettersAt {o : ℕ} {c : CExpr P.R.signature} (hc : (o, c) ∈ L) (m : ℕ) (W : List (Fin P.R.letters))
    (hW : W.length = m) (hlet : ∀ j < m, ∃ ℓ, W[j]? = some ℓ ∧ (leafLetterF Cat r.program c j).map (colF Cat) = some (colF Cat ℓ)) :
    ∀ (k : ℕ) (x : ℕ × ℕ) (a : Bool), (lettersAt o m false)[k]? = some (x, a) →
      ∃ ℓ, W[k]? = some ℓ ∧ colF Cat ℓ = colAt Cat r.program L x := by
  intro k x a h
  rw [span_lettersAt_getElem?] at h
  unfold spanAt at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨ℓ, h1, h2⟩ := hlet k ‹_›
    refine ⟨ℓ, h1, ?_⟩
    rw [colAt_of_mem hnd hc k, h2]; rfl
  · cases h


theorem colF_port {p : ℕ × Bool} {j : ℕ} {a : Letter} (h : (portWordAt (Cat.plusProgram r.program) p)[j]? = some a) :
    a ∈ Cat.letters := port_listed hinj hl hnd p a (List.mem_of_getElem? h)

theorem slots_identity (w : ℕ × Bool) (o : ℕ) (hc : (o, CExpr.identity w) ∈ L) :
    SlotsOK Cat r.program L (.identity w) o (portW P.X (Cat.plusProgram r.program) w)
      (portW P.X (Cat.plusProgram r.program) w) := by
  have hlet : ∀ j < (portWordAt (Cat.plusProgram r.program) w).length, ∃ ℓ,
      (portW P.X (Cat.plusProgram r.program) w)[j]? = some ℓ ∧
      (leafLetterF Cat r.program (CExpr.identity w) j).map (colF Cat) = some (colF Cat ℓ) := by
    intro j hj
    refine ⟨P.X.letterOf (portWordAt (Cat.plusProgram r.program) w)[j],
      by simp [portW, List.getElem?_map, List.getElem?_eq_getElem hj], ?_⟩
    simp [leafLetterF, List.getElem?_eq_getElem hj]
  refine ⟨by simp [runSrc, portW, span_length_lettersAt], by simp [runTgt, portW, span_length_lettersAt],
    slots_lettersAt hinj hl hnd hc _ _ (by simp [portW]) hlet, slots_lettersAt hinj hl hnd hc _ _ (by simp [portW]) hlet,
    fun x y φ h => by simp [RunJoins] at h⟩

theorem slots_occ (k : Fin P.R.signature.coupons) (o : ℕ) (hc : (o, CExpr.occ k) ∈ L) :
    SlotsOK Cat r.program L (.occ k) o (P.R.signature.input k) (P.R.signature.output k) := by
  refine ⟨by simp [runSrc, span_length_lettersAt], by simp [runTgt], ?_, ?_, fun x y φ h => by simp [RunJoins] at h⟩
  · refine slots_lettersAt hinj hl hnd hc _ _ rfl fun j hj => ⟨_, List.getElem?_eq_getElem hj, ?_⟩
    simp [leafLetterF, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  · intro j x a h
    simp only [runTgt] at h
    rw [range_map_getElem?] at h
    split at h
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, List.getElem?_eq_getElem ‹_›, ?_⟩
      rw [colAt_of_mem hnd hc]
      simp [leafLetterF, List.getElem?_append_right, List.getElem?_eq_getElem ‹_›]
    · cases h

theorem slots_read (a : Fin P.R.letters) (o : ℕ) (hc : (o, CExpr.read a) ∈ L) :
    SlotsOK Cat r.program L (.read a) o [a] [a] := by
  have hcol : ∀ j, colAt Cat r.program L (o, j) = colF Cat a := fun j => by
    rw [colAt_of_mem hnd hc j]; simp [leafLetterF]
  refine ⟨by simp [runSrc, lettersAt], by simp [runTgt], ?_, ?_, ?_⟩
  · intro k x b h
    rcases k with _ | k
    · simp only [runSrc, lettersAt, List.range_one, List.map_cons, List.map_nil, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨a, rfl, (hcol 0).symm⟩
    · simp [runSrc, lettersAt] at h
  · intro k x b h
    rcases k with _ | k
    · simp only [runTgt, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨a, rfl, (hcol 1).symm⟩
    · simp [runTgt] at h
  · intro x y φ h
    obtain ⟨rfl, rfl, -⟩ := h
    rw [hcol, hcol]

omit hinj hl hnd in
theorem dualWord_getElem? (w : Word) {i : ℕ} (hi : i < w.length) :
    (WordNode.dualWord w)[i]? = some (w[w.length - 1 - i].1, !w[w.length - 1 - i].2) := by
  simp only [WordNode.dualWord, List.getElem?_map]
  rw [List.getElem?_reverse hi, List.getElem?_eq_getElem (by omega)]
  rfl

theorem rev_slot {o : ℕ} {c : CExpr P.R.signature} (hc : (o, c) ∈ L) (p : ℕ × Bool)
    (hleaf : ∀ j, leafLetterF Cat r.program c j = ((portWordAt (Cat.plusProgram r.program) p)[j]?).map P.X.letterOf)
    (i : ℕ) (x : ℕ × ℕ) (a : Bool)
    (h : (lettersAt o (portWordAt (Cat.plusProgram r.program) p).length true).reverse[i]? = some (x, a)) :
    ∃ ℓ, ((WordNode.dualWord (portWordAt (Cat.plusProgram r.program) p)).map P.X.letterOf)[i]? = some ℓ ∧
      colF Cat ℓ = colAt Cat r.program L x := by
  rw [span_lettersAt_rev_getElem?] at h
  unfold spanAtRev at h
  split at h
  · rename_i hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, by rw [List.getElem?_map, dualWord_getElem? _ hi]; rfl, ?_⟩
    rw [colAt_of_mem hnd hc, hleaf, List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.getD_some]
    exact colF_flip hinj (port_listed hinj hl hnd p _ (List.getElem_mem _))
  · cases h

theorem slots_cup (w : ℕ × Bool) (o : ℕ) (hc : (o, CExpr.cup w) ∈ L) :
    SlotsOK Cat r.program L (.cup w) o []
      ((portWordAt (Cat.plusProgram r.program) w ++ WordNode.dualWord (portWordAt (Cat.plusProgram r.program) w)).map
        P.X.letterOf) := by
  have hleaf : ∀ j, leafLetterF Cat r.program (CExpr.cup w) j =
      ((portWordAt (Cat.plusProgram r.program) w)[j]?).map P.X.letterOf := fun j => rfl
  refine ⟨by simp [runSrc], by simp [runTgt, span_length_lettersAt, length_dualWord], by simp [runSrc], ?_,
    fun x y φ h => by simp [RunJoins] at h⟩
  intro k x a h
  simp only [runTgt] at h
  rw [getElem?_append_split] at h
  rw [List.map_append, getElem?_append_split]
  simp only [span_length_lettersAt, List.length_map] at h ⊢
  split at h
  · rename_i hk
    rw [if_pos hk]
    exact slots_lettersAt hinj hl hnd hc _ _ (by simp) (fun j hj => ⟨_, by
      rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl, by rw [hleaf j, List.getElem?_eq_getElem hj]; rfl⟩) k x a h
  · rename_i hk
    rw [if_neg hk]
    exact rev_slot hinj hl hnd hc w hleaf _ x a h

theorem slots_cap (w : ℕ × Bool) (o : ℕ) (hc : (o, CExpr.cap w) ∈ L) :
    SlotsOK Cat r.program L (.cap w) o
      ((WordNode.dualWord (portWordAt (Cat.plusProgram r.program) w) ++ portWordAt (Cat.plusProgram r.program) w).map
        P.X.letterOf) [] := by
  have hleaf : ∀ j, leafLetterF Cat r.program (CExpr.cap w) j =
      ((portWordAt (Cat.plusProgram r.program) w)[j]?).map P.X.letterOf := fun j => rfl
  refine ⟨by simp [runSrc, span_length_lettersAt, length_dualWord], by simp [runTgt], ?_, by simp [runTgt],
    fun x y φ h => by simp [RunJoins] at h⟩
  intro k x a h
  simp only [runSrc] at h
  rw [getElem?_append_split] at h
  rw [List.map_append, getElem?_append_split]
  simp only [span_length_lettersAt, List.length_map, List.length_reverse, length_dualWord] at h ⊢
  split at h
  · rename_i hk
    rw [if_pos hk]
    exact rev_slot hinj hl hnd hc w hleaf _ x a h
  · rename_i hk
    rw [if_neg hk]
    exact slots_lettersAt hinj hl hnd hc _ _ (by simp) (fun j hj => ⟨_, by
      rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl, by rw [hleaf j, List.getElem?_eq_getElem hj]; rfl⟩) _ x a h

theorem slots_tableSides {l : ℕ} {sp tp : ℕ × Bool} (o : ℕ) (hc : (o, CExpr.table l sp tp) ∈ L)
    (hJ : ∀ (x y : ℕ × ℕ) (φ : Bool), RunJoins (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l sp tp)
      o x y φ → colAt Cat r.program L x = colAt Cat r.program L y) :
    SlotsOK Cat r.program L (.table l sp tp) o (portW P.X (Cat.plusProgram r.program) sp)
      (portW P.X (Cat.plusProgram r.program) tp) := by
  refine ⟨by simp [runSrc, portW, span_length_lettersAt], by simp [runTgt, portW], ?_, ?_, hJ⟩
  · refine slots_lettersAt hinj hl hnd hc _ _ (by simp [portW]) fun j hj => ⟨_, by
      simp only [portW]; rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl, ?_⟩
    simp [leafLetterF, hj, List.getElem?_eq_getElem hj]
  · intro k x a h
    simp only [runTgt] at h
    rw [range_map_getElem?] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, by simp only [portW]; rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl, ?_⟩
      rw [colAt_of_mem hnd hc]
      simp [leafLetterF, List.getElem?_eq_getElem hk]
    · cases h

/-- **A crossing `Y A → B Y` keeps the colour bit along its continuations**, when `A` and `B` have one colour
bit. -/
theorem table_cols {l : ℕ} {sp tp : ℕ × Bool} {o : ℕ} (hc : (o, CExpr.table l sp tp) ∈ L) {Y : Word} {A B : Letter}
    (hs : portWordAt (Cat.plusProgram r.program) sp = Y ++ [A]) (ht : portWordAt (Cat.plusProgram r.program) tp = B :: Y)
    (hcont : ∀ j, tableCont (Cat.plusProgram r.program) sp (Y.length + 1) j = (j + Y.length) % (Y.length + 1))
    (hAB : colF Cat (P.X.letterOf A) = colF Cat (P.X.letterOf B)) :
    ∀ (x y : ℕ × ℕ) (φ : Bool), RunJoins (Cat.plusProgram r.program) (CExpr.table (S := P.R.signature) l sp tp)
      o x y φ → colAt Cat r.program L x = colAt Cat r.program L y := by
  intro x y φ h
  obtain ⟨j, hj, rfl, rfl, -⟩ := h
  rw [ht] at hj
  simp only [List.length_cons] at hj
  rw [colAt_of_mem hnd hc, colAt_of_mem hnd hc]
  simp only [hs, List.length_append, List.length_singleton, hcont, leafLetterF, ht]
  rcases j with _ | j
  · simp only [Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self _), Nat.lt_irrefl, ↓reduceIte, Nat.add_zero,
      Nat.sub_self, List.getElem?_cons_zero, Nat.lt_succ_self, List.getElem?_append_right (le_refl _),
      List.getElem?_singleton]
    simp [hAB]
  · have e : (j + 1 + Y.length) % (Y.length + 1) = j := by
      rw [show j + 1 + Y.length = j + (Y.length + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e, if_neg (by omega), if_pos (by omega), show Y.length + 1 + (j + 1) - (Y.length + 1) = j + 1 by omega]
    simp [List.getElem?_append_left (show j < Y.length by omega)]

theorem slots_goodTable {l : ℕ} {sp tp : ℕ × Bool} (o : ℕ) (hc : (o, CExpr.table l sp tp) ∈ L)
    (hg : Cat.GoodTable r.program sp tp) :
    SlotsOK Cat r.program L (.table l sp tp) o (portW P.X (Cat.plusProgram r.program) sp)
      (portW P.X (Cat.plusProgram r.program) tp) := by
  refine slots_tableSides hinj hl hnd o hc ?_
  obtain ⟨hs2, ht2, q, hq, b, hst⟩ := hg
  obtain ⟨s1, s2⟩ := sp
  obtain ⟨t1, t2⟩ := tp
  simp only at hs2 ht2
  subst hs2 ht2
  set Y := (Cat.plusProgram r.program).word (Cat.portNode r.program q b) with hY
  rcases hst with ⟨sc, cc, hs1, ht1⟩ | ⟨M, N, hM, hN, hM2, hN2, hcol, hs1, ht1⟩
  · simp only at hs1 ht1
    subst hs1 ht1
    refine table_cols hinj hl hnd hc (Y := Y) (A := Cat.colourLetter sc cc) (B := Cat.colourLetter sc cc) ?_ ?_ ?_ rfl
    · simp [portWordAt, Cat.word_catAddr r.program q hq, hY]
    · simp [portWordAt, Cat.word_catAddr r.program q hq, hY]
    · intro j
      simp only [tableCont, Bool.false_eq_true, ite_false]
      rw [PlusCatalogue.node_catAddr r.program q hq b sc cc]
      simp only [Cat.word_leafAddr r.program _ (Cat.colourLetter_mem sc cc), List.length_singleton, ite_true]
      congr 1
  · simp only at hs1 ht1
    subst hs1 ht1
    refine table_cols hinj hl hnd hc (Y := Y) (A := M) (B := N) ?_ ?_ ?_ ?_
    · simp [portWordAt, Cat.word_transAddr r.program q hq b M hM, hY]
    · simp [portWordAt, Cat.word_transAddr r.program q hq b N hN, hY]
    · intro j
      simp only [tableCont, Bool.false_eq_true, ite_false]
      rw [PlusCatalogue.node_transAddr r.program q hq b M hM]
      simp only [Cat.word_leafAddr r.program _ hM, List.length_singleton, ite_true]
      congr 1
    · unfold colF; rw [colourW_letter hinj hM, colourW_letter hinj hN, hcol]

theorem slots_marker (i j o' : ℕ) {a : Letter} (ha : a ∈ Cat.letters) (o : ℕ)
    (hc : (o, Cat.legTag r.program i j o' a) ∈ L) :
    SlotsOK Cat r.program L (Cat.legTag r.program i j o' a) o [P.X.letterOf a] [P.X.letterOf a] := by
  have hp := portWordAt_leafDual (Cat := Cat) (r := r) ha
  rw [legTag_eq] at hc ⊢
  have hfl := colF_flip hinj ha
  refine ⟨by simp [runSrc, span_length_lettersAt, hp], by simp [runTgt, hp], ?_, ?_, ?_⟩
  · intro k x b h
    simp only [runSrc, hp, List.length_singleton] at h
    rw [span_lettersAt_getElem?] at h
    unfold spanAt at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain rfl : k = 0 := by omega
      refine ⟨_, rfl, ?_⟩
      rw [colAt_of_mem hnd hc]
      simp [leafLetterF, hp, hfl]
    · cases h
  · intro k x b h
    simp only [runTgt, hp, List.length_singleton] at h
    rw [range_map_getElem?] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain rfl : k = 0 := by omega
      refine ⟨_, rfl, ?_⟩
      rw [colAt_of_mem hnd hc]
      simp [leafLetterF, hp, hfl]
    · cases h
  · intro x y φ h
    obtain ⟨j', hj', rfl, rfl, -⟩ := h
    simp only [hp, List.length_singleton] at hj'
    obtain rfl : j' = 0 := by omega
    rw [colAt_of_mem hnd hc, colAt_of_mem hnd hc]
    simp [leafLetterF, hp, tableCont]

omit hinj hl hnd in
theorem typed_occ_inv {k : Fin P.R.signature.coupons} {u v : List (Fin P.R.letters)}
    (h : CExpr.Typed P.X (Cat.plusProgram r.program) (.occ k) u v) :
    u = P.R.signature.input k ∧ v = P.R.signature.output k := by
  obtain ⟨E, ps, h⟩ := h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, -⟩ := h
  cases h1
  exact ⟨rfl, rfl⟩

theorem slots_reads (i j : ℕ) : ∀ (w : Word) (off o : ℕ) {R' : CExpr P.R.signature} {U V : List (Fin P.R.letters)},
    (∀ a ∈ w, a ∈ Cat.letters) → (∀ e ∈ leavesFrom (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o, e ∈ L) →
    LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) (Cat.readsAt r.program (Cat.legTag r.program i j) off w) R' →
    CExpr.Typed P.X (Cat.plusProgram r.program) R' U V →
    SlotsOK Cat r.program L (Cat.readsAt r.program (Cat.legTag r.program i j) off w) o U V
  | [], off, o, R', U, V, _, hsub, hL, hT => by
      simp only [PlusCatalogue.readsAt] at hL hsub ⊢
      have hR' := legRel_plain_inv (fun d ⟨i', j', o', a', h, _⟩ => by simp [PlusCatalogue.legTag] at h)
        (fun f g h => by cases h) (fun f g h => by cases h) hL
      subst hR'
      obtain ⟨rfl, rfl⟩ := typed_identity_inv hT
      exact slots_identity hinj hl hnd _ o (hsub _ (by simp [leavesFrom]))
  | a :: w, off, o, R', U, V, hw, hsub, hL, hT => by
      have ha := hw a (List.mem_cons_self ..)
      simp only [PlusCatalogue.readsAt] at hL hsub ⊢
      obtain ⟨d, R'', rfl, hd, hR''⟩ := legRel_tensor_inv
        (fun f g d ⟨i', j', o', a', h, _⟩ => by simp [PlusCatalogue.legTag] at h) hL
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, T1, T2⟩ := typed_tensor_inv hT
      have hdd : d = .identity (Cat.leafAddr r.program a, false) := by
        rw [legTag_eq] at hd
        cases hd with
        | plain h => simp [PlainLeaf] at h
        | leg h =>
            obtain ⟨i', j', o', a', h1, rfl⟩ := h
            simp only [PlusCatalogue.legTag, CExpr.table.injEq, Prod.mk.injEq, and_true] at h1
            simp [PlusCatalogue.idLeg, h1.2.1]
      subst hdd
      obtain ⟨rfl, rfl⟩ := typed_identity_inv T1
      have hp : portW P.X (Cat.plusProgram r.program) (Cat.leafAddr r.program a, false) = [P.X.letterOf a] := by
        simp [portW, portWordAt, Cat.word_leafAddr r.program a ha]
      rw [hp]
      exact slotsOK_tensor (slots_marker hinj hl hnd i j off ha o
          (hsub (o, Cat.legTag r.program i j off a) (by simp [leavesFrom, PlusCatalogue.legTag])))
        (slots_reads i j w (off + 1) _ (fun b hb => hw b (List.mem_cons_of_mem _ hb))
          (fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inr he)) hR'' T2)

/-- **The colour facts of the expansion with markers**, against the typing of the expansion with identities at the
legs. -/
theorem slots_blk : ∀ {c : CExpr P.R.signature}, Blk Cat r.program (recQ Cat K r) c →
    ∀ {c' : CExpr P.R.signature} {U V : List (Fin P.R.letters)} {o : ℕ},
    LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) c c' →
    CExpr.Typed P.X (Cat.plusProgram r.program) c' U V → (∀ e ∈ leavesFrom c o, e ∈ L) →
    SlotsOK Cat r.program L c o U V := by
  intro c hB
  induction hB with
  | plain hc =>
      rename_i c
      intro c' U V o hL hT hsub
      have hmem : (o, c) ∈ L := hsub _ (by cases c <;> simp_all [leavesFrom, PlusCatalogue.FlowLeaf])
      cases c with
      | identity p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_identity_inv hT
          exact slots_identity hinj hl hnd p o hmem
      | cup p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_cup_inv hT
          exact slots_cup hinj hl hnd p o hmem
      | cap p =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_cap_inv hT
          exact slots_cap hinj hl hnd p o hmem
      | table l s t =>
          have hR : ∀ d, ¬ LegPair (Cat.legTag r.program) (Cat.idLeg r.program) (.table l s t) d := by
            rintro d ⟨i, j, o', a, h, -⟩
            simp only [PlusCatalogue.legTag, CExpr.table.injEq] at h
            rw [h.2.1] at hc
            exact absurd hc.1 (by simp)
          obtain rfl := legRel_plain_inv hR (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_table_inv hT
          exact slots_goodTable hinj hl hnd o hmem hc
      | read a =>
          obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) hL
          obtain ⟨rfl, rfl⟩ := typed_read_inv hT
          exact slots_read hinj hl hnd a o hmem
      | _ => exact absurd hc id
  | occ hQ hu hv =>
      rename_i i j k u v
      intro c' U V o hL hT hsub
      simp only [PlusCatalogue.wrapOcc] at hL hsub ⊢
      obtain ⟨R1, X1, rfl, h1, h2⟩ := legRel_comp_inv (comp_not_legPair (r := r)) hL
      obtain ⟨O1, R2, rfl, h3, h4⟩ := legRel_comp_inv (comp_not_legPair (r := r)) h2
      obtain rfl := legRel_plain_inv (not_legPair_of_ne (r := r) (fun _ _ _ h => by cases h))
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) h3
      obtain ⟨V1, T1, T2⟩ := typed_comp_inv hT
      obtain ⟨V2, T3, T4⟩ := typed_comp_inv T2
      obtain ⟨rfl, rfl⟩ := typed_occ_inv T3
      have sub : ∀ (c : CExpr P.R.signature) (o' : ℕ), (∀ e ∈ leavesFrom c o', e ∈ leavesFrom
          (CExpr.comp (Cat.readsAt r.program (Cat.legTag r.program i j) 0 u)
            (CExpr.comp (CExpr.occ k) (Cat.readsAt r.program (Cat.legTag r.program i j) u.length v))) o) →
          ∀ e ∈ leavesFrom c o', e ∈ L := fun c o' h e he => hsub e (h e he)
      refine slotsOK_comp (slots_reads hinj hl hnd i j u 0 o hu (sub _ _ fun e he => by
          simp only [leavesFrom, List.mem_append]; exact Or.inl he) h1 T1)
        (slotsOK_comp (slots_occ hinj hl hnd k _ (hsub _ (by simp [leavesFrom])))
          (slots_reads hinj hl hnd i j v u.length _ hv (sub _ _ fun e he => by
            simp only [leavesFrom, List.mem_append, leafCount]; exact Or.inr (Or.inr he)) h4 T4))
  | comp hf hg ihf ihg =>
      rename_i f g
      intro c' U V o hL hT hsub
      obtain ⟨f', g', rfl, hLf, hLg⟩ := legRel_comp_inv (comp_not_legPair (r := r)) hL
      obtain ⟨V1, Tf, Tg⟩ := typed_comp_inv hT
      exact slotsOK_comp (ihf hLf Tf fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inl he))
        (ihg hLg Tg fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inr he))
  | tensor hf hg ihf ihg =>
      rename_i f g
      intro c' U V o hL hT hsub
      obtain ⟨f', g', rfl, hLf, hLg⟩ := legRel_tensor_inv (tensor_not_legPair (r := r)) hL
      obtain ⟨U1, U2, V1, V2, rfl, rfl, Tf, Tg⟩ := typed_tensor_inv hT
      exact slotsOK_tensor (ihf hLf Tf fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inl he))
        (ihg hLg Tg fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inr he))

end Leaves

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The colour bit is constant along every run** of the expansion with markers, at a well-typed covered record
whose content is a box on the empty string. -/
theorem Record.colAt_runLinked (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = []) {x y : ℕ × ℕ}
    (h : RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y) :
    colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) x =
      colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) y := by
  have hB := Record.plusTagged_blk htr r hcov
  have hL : LegRel (LegPair (Cat.legTag r.program) (Cat.idLeg r.program)) (Record.plusTagged Cat K r).2
      (Record.plusWithG Cat (Cat.idLeg r.program) K r).2 := plusWithG_legRel Cat K r
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program) (Cat.idLeg r.program i j o a)
      [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨E, ps, hE⟩ := Record.plusWithG_closes Cat K r (Cat.idLeg r.program) hleg hl hold hwt hcov hroot hwords
  have hnd : ((leavesFrom (Record.plusTagged Cat K r).2 0).map Prod.fst).Nodup := by
    rw [leavesFrom_fst]; exact List.nodup_range'
  obtain ⟨-, -, -, -, hJ⟩ := slots_blk hinj hl hnd hB (o := 0) hL ⟨E, ps, hE⟩ (fun e he => he)
  induction h with
  | rel a b hab => obtain ⟨φ, hj⟩ := hab; exact hJ a b φ hj
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SymPlGH.Paper.Section14Record
