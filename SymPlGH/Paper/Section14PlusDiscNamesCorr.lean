module

public import SymPlGH.Paper.Section14PlusDiscNamesOn

/-!
# The letters of another text that carry the names of the letters of `D⁺` (Section 14.10, Lemma 14.47)

A letter `ℓ` of a closed text `c` corresponds to a letter `ℓT` of the text `D⁺` of the record (`Record.corrD`) when
every chain of `D⁺` from the reader of a variable `vT` to `ℓT` at the text tuple `yT` has a twin in `c` at the text tuple
`y`: a chain from the reader of a variable `vD` of `c` with `κrel vD vT` to `ℓ` whose transport follows the same
bijection. The letter map `Record.lmD` takes a letter of `D⁺` to a corresponding letter of `c` where there is one. The
places of the nodes compared are those of the letters off the colour wires (`Record.labD`), and the start of the run of
a leaf in `c` is the reader of a variable related by `κrel` to the variable of a start of `D⁺` (`Record.svD`).

When every letter off the colour wires of an occurrence of a node is reached in `D⁺` from the reader of a variable and
has a corresponding letter in `c` (`Record.TotalD`), and `κrel` relates at most one variable of `c` to a variable of
`D⁺`, the facts on the runs along the chains of `c` follow from those of `D⁺` (Lemma 14.47 at `D⁺`):

* `entriesOn_of_total`: the images of the letters of the occurrences have typed letters in `c`;
* `strandsOn_of_total`: **the names change by the value of the joint at a joint of a ribbon, and the label at the start
  is moved by the value of the chain from the start, along the chains of `c`**;
* `labD_part`, `labD_leaf`: the places off the colour wires pass from a child to its parent and include the place of the
  letter of a labelled leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section VarLetters

variable {n : ℕ} {S : CouponSignature n}

/-- The variables of the readers of a compressed expression lie in its range of variables. -/
theorem varLetters_snd_range : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o →
    vb ≤ v ∧ v < vb + (CExpr.varKinds c).length
  | .comp f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      simp only [CExpr.varKinds, List.length_append]
      rcases h with h | h
      · have := varLetters_snd_range f vb o x v h; omega
      · have := varLetters_snd_range g _ _ x v h
        have : nVars f = (CExpr.varKinds f).length := rfl
        omega
  | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      simp only [CExpr.varKinds, List.length_append]
      rcases h with h | h
      · have := varLetters_snd_range f vb o x v h; omega
      · have := varLetters_snd_range g _ _ x v h
        have : nVars f = (CExpr.varKinds f).length := rfl
        omega
  | .read _, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      simp [CExpr.varKinds, h.2]
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, -, rfl⟩ := h
      simp [CExpr.varKinds]; omega
  | .occ _, _, _, _, _, h => by simp [varLetters] at h
  | .identity _, _, _, _, _, h => by simp [varLetters] at h
  | .cup _, _, _, _, _, h => by simp [varLetters] at h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, h => by simp [varLetters] at h

/-- **A variable has at most one reader.** -/
theorem varLetters_reader_unique : ∀ (c : CExpr S) (vb o : ℕ) {x x' : ℕ × ℕ} {v : ℕ}, (x, v) ∈ varLetters c vb o →
    (x', v) ∈ varLetters c vb o → x = x'
  | .comp f g, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact varLetters_reader_unique f vb o h h'
      · have := varLetters_snd_range f vb o x v h; have := varLetters_snd_range g _ _ x' v h'
        have : nVars f = (CExpr.varKinds f).length := rfl; omega
      · have := varLetters_snd_range f vb o x' v h'; have := varLetters_snd_range g _ _ x v h
        have : nVars f = (CExpr.varKinds f).length := rfl; omega
      · exact varLetters_reader_unique g _ _ h h'
  | .tensor f g, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact varLetters_reader_unique f vb o h h'
      · have := varLetters_snd_range f vb o x v h; have := varLetters_snd_range g _ _ x' v h'
        have : nVars f = (CExpr.varKinds f).length := rfl; omega
      · have := varLetters_snd_range f vb o x' v h'; have := varLetters_snd_range g _ _ x v h
        have : nVars f = (CExpr.varKinds f).length := rfl; omega
      · exact varLetters_reader_unique g _ _ h h'
  | .read _, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h h'
      rw [h.1, h'.1]
  | .select ls, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h h'
      obtain ⟨j, hj, rfl, e⟩ := h
      obtain ⟨j', hj', rfl, e'⟩ := h'
      have : j = j' := by omega
      rw [this]
  | .occ _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .identity _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .cup _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .cap _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, _, h, _ => by simp [varLetters] at h

end VarLetters

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {RT : RecordDatum P.L} {G : Type}
  [Group G] (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (κrel : ℕ → ℕ → Prop) (c : CExpr P.R.signature) (y yT : List (Fin d))

variable (act)

set_option quotPrecheck false
set_option hygiene false

/-- A chain with its pair at the text `e` and the text tuple `z`. -/
local notation "𝐏𝐂" => PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
  P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1

/-- **The places of a node off the colour wires**: the letter of the word of `Y` at `p`, where there is one, is no
colour letter. -/
def Record.labD (Y p : ℕ) : Prop :=
  ∀ a, ((Record.tws Cat K r).word Y)[p]? = some a → Cat.isColour a = false

/-- **A letter `ℓ` of `c` corresponds to a letter `ℓT` of `D⁺`**: every chain of `D⁺` at `yT` from the reader of a
variable `vT` to `ℓT` whose transport follows `Φ` has a twin in `c` at `y`, from the reader of a variable `vD` with
`κrel vD vT` to `ℓ`, whose transport follows `Φ`. -/
def Record.corrD (ℓT ℓ : ℕ × ℕ) : Prop :=
  ∀ (x₀T : ℕ × ℕ) (vT : ℕ) (Φ : Equiv.Perm (Σ s, Fin (RT.slots s))),
    (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 → 𝐏𝐂 (Record.plusD Cat K r) yT x₀T ℓT Φ →
      ∃ x₀D vD, (x₀D, vD) ∈ varLetters c 0 0 ∧ κrel vD vT ∧ 𝐏𝐂 c y x₀D ℓ Φ

/-- **The letter of `c` of a letter of `D⁺`**: a corresponding letter, where there is one. -/
def Record.lmD (ℓT : ℕ × ℕ) : ℕ × ℕ :=
  open Classical in
  if h : ∃ ℓ, Record.corrD Cat K r TL act code κrel c y yT ℓT ℓ then h.choose else ℓT

/-- **The start of the run of a leaf `Y` in `c`**: the reader of a variable `v` of `c` related by `κrel` to the
variable of the reader `x₀T` of a start of `D⁺` joined at `yT` to the letter of `Y` at its first occurrence. -/
def Record.svD (Y v : ℕ) : Prop :=
  ∃ x₀T x0, ((Record.ribbonDiagram Cat K r).path Y).head? = some x0 ∧
    (x₀T, Record.startLabel Cat K r x₀T) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
    κrel v (Record.startLabel Cat K r x₀T) ∧
    ∃ Φ, 𝐏𝐂 (Record.plusD Cat K r) yT x₀T (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x0) 0) Φ

/-- **Every letter off the colour wires of an occurrence of a node is reached in `D⁺` from the reader of a variable and
has a corresponding letter in `c`.** -/
def Record.TotalD : Prop :=
  ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
    Record.labD Cat K r Y p →
    (∃ x₀T vT Φ, (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      𝐏𝐂 (Record.plusD Cat K r) yT x₀T (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p) Φ) ∧
    ∃ ℓ, Record.corrD Cat K r TL act code κrel c y yT (blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p) ℓ

variable {Cat K r TL act hτ code κrel c y yT}

theorem lmD_spec {ℓT : ℕ × ℕ} (h : ∃ ℓ, Record.corrD Cat K r TL act code κrel c y yT ℓT ℓ) :
    Record.corrD Cat K r TL act code κrel c y yT ℓT (Record.lmD Cat K r TL act code κrel c y yT ℓT) := by
  unfold Record.lmD
  split_ifs
  exact h.choose_spec

/-- **The places off the colour wires pass from a child to its parent.** -/
theorem labD_part {Q c' ch dd : ℕ} {b : Bool} (hs : Record.slotOf Cat K r Q c' = some (ch, dd, b)) (hch : ch < Q)
    {p : ℕ} (hp : p < ((Record.tws Cat K r).word ch).length) (hl : Record.labD Cat K r ch p) :
    Record.labD Cat K r Q (dd + if b then ((Record.tws Cat K r).word ch).length - 1 - p else p) := by
  intro a ha
  rcases slotAt_of_slotOf Cat K r hs hch with ⟨a₁, a₂, hc, ⟨rfl, h1, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩⟩ |
      ⟨hdl, hX, rfl, rfl⟩
  · rw [cat_facts hc] at ha
    simp only [h1, ↓reduceIte, Bool.false_eq_true, zero_add] at ha
    rw [List.getElem?_append_left hp] at ha
    exact hl a ha
  · rw [cat_facts hc] at ha
    simp only [h2, ↓reduceIte, Bool.false_eq_true] at ha
    rw [List.getElem?_append_right (by split <;> simp)] at ha
    have e : (if a₁ < Q then (Record.tws Cat K r).word a₁ else []).length = (if a₁ < Q then
        ((Record.tws Cat K r).word a₁).length else 0) := by split <;> simp
    rw [e, Nat.add_sub_cancel_left] at ha
    exact hl a ha
  · rw [dual_facts hdl] at ha
    simp only [hX, ↓reduceIte, zero_add, WordNode.dualWord, List.getElem?_map, List.getElem?_reverse (by omega :
      ((Record.tws Cat K r).word ch).length - 1 - p < ((Record.tws Cat K r).word ch).length)] at ha
    have e : ((Record.tws Cat K r).word ch).length - 1 - (((Record.tws Cat K r).word ch).length - 1 - p) = p := by omega
    rw [e] at ha
    cases hq : ((Record.tws Cat K r).word ch)[p]? with
    | none => rw [hq] at ha; cases ha
    | some a' =>
      rw [hq] at ha
      simp only [Option.map_some, Option.some.injEq] at ha
      subst ha
      rw [isColour_fst (Cat := Cat) (a := (a'.1, !a'.2)) (b := a') rfl]
      exact hl a' hq

/-- **The place of the letter of a labelled leaf is off the colour wires.** -/
theorem labD_leaf {Y : ℕ} (h : Record.LabelLeaf (Cat := Cat) (K := K) (r := r) Y) : Record.labD Cat K r Y 0 := by
  obtain ⟨c₀, o, hn, hc⟩ := h
  intro a ha
  have hword : (Record.tws Cat K r).word Y = [(c₀, o)] := by rw [word_eq_readBefore, hn]; rfl
  rw [hword] at ha
  simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
  rw [← ha]; exact hc

/-- The letter of an occurrence of a node of `D⁺` at a place. -/
local notation "𝐥𝐓" => fun (Y : ℕ) (x : Occ) (p : ℕ) => blockLetter (Record.tws Cat K r) Y (Record.occOf Cat K r x) p

/-- **The images of the letters off the colour wires of the occurrences have typed letters in `c`**, for a letter map
taking every such letter reached from a reader in `D⁺` to a corresponding letter. -/
theorem entriesOn_of_corr {lm : ℕ × ℕ → ℕ × ℕ}
    (hlk : ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
      Record.labD Cat K r Y p → ∃ x₀T vT Φ, (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        𝐏𝐂 (Record.plusD Cat K r) yT x₀T (𝐥𝐓 Y x p) Φ)
    (hlm : ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
      Record.labD Cat K r Y p → Record.corrD Cat K r TL act code κrel c y yT (𝐥𝐓 Y x p) (lm (𝐥𝐓 Y x p))) :
    Record.EntriesOn Cat K r TL (Record.labD Cat K r) c lm := by
  intro Y x hx p hp hl
  obtain ⟨x₀T, vT, Φ, hv, hpc⟩ := hlk Y x hx p hp hl
  obtain ⟨-, -, -, -, -, -, a, a', -, ha', -⟩ := hlm Y x hx p hp hl x₀T vT Φ hv hpc
  exact ⟨a', ha'⟩

/-- **The images of the letters off the colour wires of the occurrences have typed letters in `c`.** -/
theorem entriesOn_of_total (hT : Record.TotalD Cat K r TL act code κrel c y yT) :
    Record.EntriesOn Cat K r TL (Record.labD Cat K r) c (Record.lmD Cat K r TL act code κrel c y yT) :=
  entriesOn_of_corr (fun Y x hx p hp hl => (hT Y x hx p hp hl).1)
    (fun Y x hx p hp hl => lmD_spec (hT Y x hx p hp hl).2)

variable (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
  (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

include hσ hdualL hds in
/-- **The facts on the runs along the chains of `c` follow from those of `D⁺`** (Lemma 14.47 at `D⁺`, at the text tuple
`yT`), for a letter map taking every letter off the colour wires of an occurrence, reached from a reader in `D⁺`, to a
corresponding letter: when the names of `D⁺` satisfy the facts of Lemma 14.45 (`hN`) and `κrel` relates at most one
variable of `c` to a variable of `D⁺`. -/
theorem strandsOn_of_corr {lm : ℕ × ℕ → ℕ × ℕ}
    (hN : (Record.ribbonDiagram Cat K r).Names (Record.leafVals Cat K r TL hτ code yT)
      (Record.namesJ Cat K r TL hτ code yT) (Record.namesSt Cat K r TL hτ code yT))
    (hκ : ∀ vD vD' vT, κrel vD vT → κrel vD' vT → vD = vD')
    (hlk : ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
      Record.labD Cat K r Y p → ∃ x₀T vT Φ, (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        𝐏𝐂 (Record.plusD Cat K r) yT x₀T (𝐥𝐓 Y x p) Φ)
    (hlm : ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
      Record.labD Cat K r Y p → Record.corrD Cat K r TL act code κrel c y yT (𝐥𝐓 Y x p) (lm (𝐥𝐓 Y x p))) :
    Record.StrandsOn Cat K r TL hτ code (Record.labD Cat K r) c lm (Record.svD Cat K r TL act code κrel yT) y yT := by
  have hin : ∀ s, inPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (inLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hout : ∀ s, outPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (outLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  refine ⟨fun Y k hk x x' hl hh => ?_, fun Y hY x hx => ?_⟩
  · -- junction
    have hJ := hN.junction Y k hk x x' hl hh
    have hxm : x ∈ (Record.ribbonDiagram Cat K r).path Y :=
      RibbonDiagram.mem_path.mpr ⟨k, by omega, List.mem_of_getLast? hl⟩
    have hx'm : x' ∈ (Record.ribbonDiagram Cat K r).path Y :=
      RibbonDiagram.mem_path.mpr ⟨k + 1, hk, List.mem_of_mem_head? hh⟩
    refine ⟨fun _ => ⟨hxm, hx'm⟩, fun p hp hlab => ?_⟩
    obtain ⟨x₀T, vT, Φ, hv, hpc⟩ := hlk Y x hxm p hp hlab
    obtain ⟨x₀D, vD, hvD, hκ1, hD1⟩ := hlm Y x hxm p hp hlab x₀T vT Φ hv hpc
    have hpc2 := PairChainOK.trans code act _ hin hout hσ hdualL hds hpc (hJ p hp)
    obtain ⟨x₀D', vD', hvD', hκ2, hD2⟩ := hlm Y x' hx'm p hp hlab x₀T vT _ hv hpc2
    have e1 : vD' = vD := hκ vD' vD vT hκ2 hκ1
    subst e1
    have e2 : x₀D' = x₀D := varLetters_reader_unique c 0 0 hvD' hvD
    subst e2
    have := PairChainOK.trans code act _ hin hout hσ hdualL hds hD1.symm hD2
    rwa [mul_inv_cancel_right] at this
  · -- start
    intro hL hlab
    obtain ⟨x₀T, hmem, hpc⟩ := hN.start Y hY x hx hL hlab
    rw [startEndOf_rd] at hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hx
    have hxm : x ∈ (Record.ribbonDiagram Cat K r).path Y := List.mem_of_mem_head? hx
    obtain ⟨x₀D, vD, hvD, hκ', hD⟩ := hlm Y x hxm 0 hL (labD_leaf hlab) x₀T _ _ hmem hpc
    exact ⟨x₀D, vD, hvD, ⟨x₀T, x, hx, hmem, hκ', _, hpc⟩, hD⟩

include hσ hdualL hds in
/-- **The facts on the runs along the chains of `c` follow from those of `D⁺`**, for the letter map `Record.lmD`, when
every letter off the colour wires of an occurrence has a corresponding letter in `c` (`Record.TotalD`). -/
theorem strandsOn_of_total
    (hN : (Record.ribbonDiagram Cat K r).Names (Record.leafVals Cat K r TL hτ code yT)
      (Record.namesJ Cat K r TL hτ code yT) (Record.namesSt Cat K r TL hτ code yT))
    (hκ : ∀ vD vD' vT, κrel vD vT → κrel vD' vT → vD = vD')
    (hT : Record.TotalD Cat K r TL act code κrel c y yT) :
    Record.StrandsOn Cat K r TL hτ code (Record.labD Cat K r) c (Record.lmD Cat K r TL act code κrel c y yT)
      (Record.svD Cat K r TL act code κrel yT) y yT :=
  strandsOn_of_corr hσ hdualL hds hN hκ (fun Y x hx p hp hl => (hT Y x hx p hp hl).1)
    (fun Y x hx p hp hl => lmD_spec (hT Y x hx p hp hl).2)

/-! ## One letter map for a family of text tuples -/

variable (Cat K r TL act code κrel c) in
/-- **A letter `ℓ` of `c` corresponds to a letter `ℓT` of `D⁺` at every admissible pair of text tuples** (`Adm y yT`,
`y` of `c`, `yT` of `D⁺`). -/
def Record.corrA (Adm : List (Fin d) → List (Fin d) → Prop) (ℓT ℓ : ℕ × ℕ) : Prop :=
  ∀ y yT, Adm y yT → Record.corrD Cat K r TL act code κrel c y yT ℓT ℓ

variable (Cat K r TL act code κrel c) in
/-- **The letter of `c` of a letter of `D⁺` for a family of text tuples**: a letter corresponding at every admissible
pair, where there is one. -/
def Record.lmA (Adm : List (Fin d) → List (Fin d) → Prop) (ℓT : ℕ × ℕ) : ℕ × ℕ :=
  open Classical in
  if h : ∃ ℓ, Record.corrA Cat K r TL act code κrel c Adm ℓT ℓ then h.choose else ℓT

variable (Cat K r TL act code κrel c) in
/-- **Every letter off the colour wires of an occurrence of a node is reached in `D⁺` from the reader of a variable at
every admissible pair and has a letter in `c` corresponding at every admissible pair.** -/
def Record.TotalA (Adm : List (Fin d) → List (Fin d) → Prop) : Prop :=
  ∀ Y x, x ∈ (Record.ribbonDiagram Cat K r).path Y → ∀ p < ((Record.tws Cat K r).word Y).length,
    Record.labD Cat K r Y p →
    (∀ y yT, Adm y yT → ∃ x₀T vT Φ, (x₀T, vT) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      𝐏𝐂 (Record.plusD Cat K r) yT x₀T (𝐥𝐓 Y x p) Φ) ∧
    ∃ ℓ, Record.corrA Cat K r TL act code κrel c Adm (𝐥𝐓 Y x p) ℓ

theorem lmA_spec {Adm : List (Fin d) → List (Fin d) → Prop} {ℓT : ℕ × ℕ}
    (h : ∃ ℓ, Record.corrA Cat K r TL act code κrel c Adm ℓT ℓ) :
    Record.corrA Cat K r TL act code κrel c Adm ℓT (Record.lmA Cat K r TL act code κrel c Adm ℓT) := by
  unfold Record.lmA
  split_ifs
  exact h.choose_spec

/-- **The images under `Record.lmA` of the letters off the colour wires have typed letters in `c`**, at an admissible
pair. -/
theorem entriesOn_of_totalA {Adm : List (Fin d) → List (Fin d) → Prop}
    (hT : Record.TotalA Cat K r TL act code κrel c Adm) (hA : Adm y yT) :
    Record.EntriesOn Cat K r TL (Record.labD Cat K r) c (Record.lmA Cat K r TL act code κrel c Adm) :=
  entriesOn_of_corr (yT := yT) (y := y) (fun Y x hx p hp hl => (hT Y x hx p hp hl).1 y yT hA)
    (fun Y x hx p hp hl => lmA_spec (hT Y x hx p hp hl).2 y yT hA)

include hσ hdualL hds in
/-- **The facts on the runs along the chains of `c` for the letter map `Record.lmA`**, at an admissible pair. -/
theorem strandsOn_of_totalA {Adm : List (Fin d) → List (Fin d) → Prop}
    (hN : (Record.ribbonDiagram Cat K r).Names (Record.leafVals Cat K r TL hτ code yT)
      (Record.namesJ Cat K r TL hτ code yT) (Record.namesSt Cat K r TL hτ code yT))
    (hκ : ∀ vD vD' vT, κrel vD vT → κrel vD' vT → vD = vD')
    (hT : Record.TotalA Cat K r TL act code κrel c Adm) (hA : Adm y yT) :
    Record.StrandsOn Cat K r TL hτ code (Record.labD Cat K r) c (Record.lmA Cat K r TL act code κrel c Adm)
      (Record.svD Cat K r TL act code κrel yT) y yT :=
  strandsOn_of_corr hσ hdualL hds hN hκ (fun Y x hx p hp hl => (hT Y x hx p hp hl).1 y yT hA)
    (fun Y x hx p hp hl => lmA_spec (hT Y x hx p hp hl).2 y yT hA)

end SymPlGH.Paper.Decorations
