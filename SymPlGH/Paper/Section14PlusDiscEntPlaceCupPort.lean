module

public import SymPlGH.Paper.Section14PlusDiscEntMcomp
public import SymPlGH.Paper.Section14PlusDiscEntCupNode
public import SymPlGH.Paper.Section14PlusDiscEntIdentNode
public import SymPlGH.Paper.Section14PlusDiscNodeStepAt
public import SymPlGH.Paper.Section14PlusDiscPlaceCupPort
public import SymPlGH.Paper.Section14PlusDiscFamilyEntFront

/-!
# The typed letters of the images at the local tensor of a cup placed in a front (Section 14.10, Lemma 14.47)

A cup placed in an identity has as expansion `1_w ; (1 ⊗ (cup ⊗ 1))` and as local tensor in its port the identity of
the first part of `w`, the cup of the string of the node and the identity of the rest. The typed letters of a tree of
identities are those of its target (`isIdTree_entry`), and a tensor product reads its target as the two targets at
their right lifts (`typedTgt_tensor_left`, `typedTgt_tensor_right`); so a letter of `D⁺` whose image is the letter at
the same place of the target of a part of the disc with the same target letters has its typed letter there
(`Record.entSim_of_tgtRead`). With the five letter entries of the port, the letters of the identity, of the two
identities beside the cup and of the cup are at their images (`Record.entInvPort_placeCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Words

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

/-- **A segment of a typed word**: the letter `j` of the middle part `v` of `u v z`, read at the right lift `l` of the
whole, is the letter `j` of `v` read at the right lift moved past `z`. -/
theorem typedWord_seg (u v z : List (Fin P.R.letters)) (l : H) (j : ℕ) (hj : j < v.length) :
    (T.word (u ++ v ++ z) (leftLift T.σ (u ++ v ++ z) l))[u.length + j]? =
      (T.word v (leftLift T.σ v (leftLift T.σ z l)))[j]? := by
  rw [T.word_append, List.getElem?_append_left (by
      rw [LiftedLetters.length_word, List.length_append]; omega),
    T.word_append, List.getElem?_append_right (by rw [LiftedLetters.length_word]; omega),
    LiftedLetters.length_word, Nat.add_sub_cancel_left]
  congr 2
  simp only [leftLift, wordPerm_append, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

end Words

section Tens

variable {P : PlusData} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐎" => outPC T P.X ws
local notation "𝐋" => outLettersC P.X ws

/-- **The target of a tensor product at a letter of its first factor.** -/
theorem typedTgt_tensor_left (f g : CExpr P.R.signature) (l : H) {j : ℕ} (hj : j < (𝐋 f).length) :
    (T.word (𝐋 (.tensor f g)) (permLift (𝐎 (.tensor f g)) l))[j]? =
      (T.word (𝐋 f) (permLift (𝐎 f) (permLift (𝐎 g) l)))[j]? := by
  have h := typedWord_seg T [] (𝐋 f) (𝐋 g) l j hj
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
  simpa only [outPC, outLettersC, permLift, leftLift] using h

/-- **The target of a tensor product at a letter of its second factor.** -/
theorem typedTgt_tensor_right (f g : CExpr P.R.signature) (l : H) {j : ℕ} (hj : j < (𝐋 g).length) :
    (T.word (𝐋 (.tensor f g)) (permLift (𝐎 (.tensor f g)) l))[(𝐋 f).length + j]? =
      (T.word (𝐋 g) (permLift (𝐎 g) l))[j]? := by
  have h := typedWord_seg T (𝐋 f) (𝐋 g) [] l j hj
  simp only [List.append_nil, leftLift_nil] at h
  simpa only [outPC, outLettersC, permLift, leftLift] using h

end Tens

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐋" => outLettersC P.X (𝐖)
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr
local notation "𝐀𝐩" c:arg w:arg => Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program
  (List.take (discLetters Cat r.program (Prod.fst c)).length w))
local notation "𝐁𝐩" c:arg w:arg => Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program
  (List.drop (discLetters Cat r.program (Prod.fst c)).length w))
local notation "𝐂𝐩" => Cat.cupPorts r.program (Section14Composite.leafPorts Cat r.program (Cat.flatW (r.program.word p)))
local notation "𝐭𝐏" c:arg w:arg => (Term.tensor (.ident (List.take (discLetters Cat r.program (Prod.fst c)).length w))
  (.tensor (.atom ((𝐊).cup (Cat.flatW (r.program.word p))))
    (.ident (List.drop (discLetters Cat r.program (Prod.fst c)).length w))) : Term Letter (Section14Composite.Piece P))

/-- **The typed letters of a tree of identities read at the target of a part of the disc of the root**: every letter
whose image is the letter at a place of the target of a part `f` of the written-out disc, with the same typed letter
there, has its typed letters at its image. -/
theorem Record.entSim_of_tgtRead {c f : CExpr P.R.signature} (hc : IsIdTree c) {o oD iD vbD : ℕ} {l l' : H}
    (hD : PosAtL 𝐎 1 (𝐜𝐃) f oD iD vbD l')
    (hmap : ∀ (j : ℕ) (x : ℕ × ℕ) (a : Fin RT.letters), U x → ((runTgt (𝐖) c o)[j]?).map Prod.fst = some x →
      (T.word (𝐋 c) (permLift (𝐎 c) l))[j]? = some a →
      ∃ k : ℕ, ((runTgt (𝐖) f oD)[k]?).map Prod.fst = some (𝐌 x) ∧ (T.word (𝐋 f) (permLift (𝐎 f) l'))[k]? = some a) :
    𝐄𝐒 c o l := by
  intro x a hx ha
  obtain ⟨j, hj, haj⟩ := isIdTree_entry hc l o x a ha
  obtain ⟨k, hk, hak⟩ := hmap j x a hx hj haj
  exact ⟨a, LeafEntry.mono (leafInfo_sub_of_posAtL hD) (leafEntry_tgt (fun _ => rfl) l' f oD k hk hak), rfl⟩

/-- A root entry with the normalized path of an entry of a part at the path `Pth`. -/
theorem port_entry' {Pth q : List Step} {oT : ℕ} {k : LetterPart} {E : List LetterEntry}
    (hent : ∀ e ∈ E, ∃ e0 ∈ 𝐄, e0.1 ++ e0.2.2.1 = Pth ++ (e.1 ++ e.2.2.1) ∧ e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2)
    (he : partL q oT k ∈ E) :
    ∃ pos w q', (pos, w, (q', oT, k)) ∈ 𝐄 ∧ pos ++ q' = Pth ++ q := by
  obtain ⟨⟨pos, w, q', lk⟩, he0, hp, -, hk⟩ := hent _ he
  simp only [partL] at hp hk
  subst hk
  exact ⟨pos, w, q', he0, by simpa using hp⟩

variable (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
  (hdualL : ∀ (m : H) (y : Letter),
    T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

include hσ hdualL hds in
/-- **The step of a cup placed in an identity, at its local tensor in its port**: from the five root entries of the
port, the letters of the identity of the node, of the two identities beside the cup and of the cup are at their images
in the identities of the two parts of the string and the nested cups of the letters of the string of the cup. -/
theorem Record.entInvPort_placeCup (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) (hw : WrapNodeAt Cat K r i o) :
    Record.EntInvPort Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  intro iT vbT lT hT Pth t hlink iD vbD lD hD hl
  subst hl
  obtain ⟨hport, hkept, hent⟩ := hlink
  obtain ⟨c, w, hc, hw', rfl⟩ := Record.partsAt'_placeCup_port he hport
  obtain ⟨-, c', hc', hx⟩ := Record.xAt_placeCup hw he
  rw [hc] at hc'; cases hc'
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hp : p < r.program.length := HD.below _ (List.mem_of_getElem? he)
  obtain ⟨-, hpa⟩ := envParts'_port Cat leg cands K r hw'
  obtain ⟨q, hq, hxa, hwq⟩ := Record.plusAt_of_port_ident Cat K r leg cands
    (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) HD.below a hpa
  have hxA : Record.xAt Cat K r a = .identity (Cat.flatAddr r.program q, false) := by simp [Record.xAt, hxa]
  have hpw : portWordAt (𝐖) (Cat.flatAddr r.program q, false) = w := by
    rw [portWordAt_flatAddr_false Cat r.program hq, hwq]
  have hLw : Cat.Listed w := by rw [hwq]; exact listed_flatW Cat _
  have hwd := portWordAt_flatAddr_false Cat r.program hp
  have hX : Cat.Listed (Cat.flatW (r.program.word p)) := listed_flatW Cat _
  obtain ⟨-, -, -, -, -, -, hl₂, -, -, hk, -, -, -, -⟩ := Record.placeCup_portTyping (T := T) HD hnc hrot hS hw he c w hc hw'
  obtain ⟨ci, hci, -⟩ := id hw
  obtain ⟨-, lo, -⟩ := Record.nodeLetters_port HD hnc hrot hS hi hci hport
  -- names of the parts
  have hLt : Cat.Listed (w.take (discLetters Cat r.program c.1).length) := fun y hy => hLw y (List.mem_of_mem_take hy)
  have hLd : Cat.Listed (w.drop (discLetters Cat r.program c.1).length) := fun y hy => hLw y (List.mem_of_mem_drop hy)
  have hmw : (discLetters Cat r.program c.1).length ≤ w.length := by
    simp only [Section14Composite.leafPorts, List.length_map, List.length_take] at hk
    omega
  have hLA : 𝐋 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program
      (w.take (discLetters Cat r.program c.1).length))) =
      (w.take (discLetters Cat r.program c.1).length).map P.X.letterOf := by
    rw [(rot_idPorts_letters Cat r.program _).2, pws_leafPorts _ hLt]
  have hLB : 𝐋 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program
      (w.drop (discLetters Cat r.program c.1).length))) =
      (w.drop (discLetters Cat r.program c.1).length).map P.X.letterOf := by
    rw [(rot_idPorts_letters Cat r.program _).2, pws_leafPorts _ hLd]
  have hL1 : 𝐋 (Cat.idPorts r.program (Cat.ports r.program c.1)) = (discLetters Cat r.program c.1).map P.X.letterOf :=
    (rot_idPorts_letters Cat r.program _).2
  have hL2 : 𝐋 (Cat.idPorts r.program (Cat.ports r.program c.2)) =
      (Cat.pws r.program (Cat.ports r.program c.2)).map P.X.letterOf :=
    (rot_idPorts_letters Cat r.program _).2
  have hlen2 : (Cat.pws r.program (Cat.ports r.program c.2)).length =
      (w.drop (discLetters Cat r.program c.1).length).length := by
    rw [← runTgt_idPorts_length_pws Cat r.program _ 0, ← runSrc_idPortsR, wireIdents_length, hl₂]
    simp [Section14Composite.leafPorts]
  have hx' : Record.xAt Cat K r i = .comp (.identity (Cat.flatAddr r.program q, false))
      (.tensor (Cat.idPorts r.program (Cat.ports r.program c.1))
        (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program c.2)))) := by
    rw [hx, hxA]
  rw [hx'] at lo
  -- the target letters of `g` and of the local tensor agree
  change 𝐋 (Cat.idPorts r.program (Cat.ports r.program c.1)) ++
      (𝐋 (.cup (Cat.flatAddr r.program p, false)) ++ 𝐋 (Cat.idPorts r.program (Cat.ports r.program c.2))) =
    𝐋 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program
      (w.take (discLetters Cat r.program c.1).length))) ++
      (𝐋 (Cat.cupPorts r.program (Section14Composite.leafPorts Cat r.program (Cat.flatW (r.program.word p)))) ++
        𝐋 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program
          (w.drop (discLetters Cat r.program c.1).length)))) at lo
  obtain ⟨h1eq, lo'⟩ := List.append_inj lo (by rw [hL1, hLA]; simp [List.length_take]; omega)
  obtain ⟨hCeq, h2eq⟩ := List.append_inj' lo' (by rw [hL2, hLB, List.length_map, List.length_map, hlen2])
  have hgf : 𝐋 (.tensor (Cat.idPorts r.program (Cat.ports r.program c.1))
        (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program c.2)))) =
      𝐋 (.tensor (𝐀𝐩 c w) (.tensor (𝐂𝐩) (𝐁𝐩 c w))) := lo
  have hOgf : 𝐎 (.tensor (Cat.idPorts r.program (Cat.ports r.program c.1))
        (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program c.2)))) =
      𝐎 (.tensor (𝐀𝐩 c w) (.tensor (𝐂𝐩) (𝐁𝐩 c w))) := by
    unfold outPC; rw [hgf]
  have hOC : 𝐎 (𝐂𝐩) = 1 := (ins_cupPorts_plain Cat r.program T hσ _).2.1
  have hlA : (𝐋 (𝐀𝐩 c w)).length = (discLetters Cat r.program c.1).length := by
    rw [hLA, List.length_map, List.length_take]; omega
  -- the entries
  have hL5 := Record.letterEs'_placeCup_port (o := o) (ext := ext) he hc hw'
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by simp [Record.childOff, hx', compressedBase]
  have hoR1 : Record.childOff Cat K r i [Step.compR, Step.tens_l] o = o + 1 := by
    simp [Record.childOff, hx', compressedBase, leafCount]
  have hoR2 : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o =
      o + 1 + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) := by
    simp [Record.childOff, hx', compressedBase, leafCount]
  have hoR3 : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o =
      o + 1 + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) + 1 := by
    simp [Record.childOff, hx', compressedBase, leafCount]
  rw [hL5] at hent
  obtain ⟨pos₁, w₁, q₁, he₁, hp₁⟩ := port_entry' (q := [Step.tens_l]) (oT := Record.childOff Cat K r i [Step.compL] o)
    (k := .idents [w.length] 0 (some (discLetters Cat r.program c.1).length)) hent (by simp)
  obtain ⟨pos₂, w₂, q₂, he₂, hp₂⟩ := port_entry' (q := [Step.tens_r, Step.tens_r])
    (oT := Record.childOff Cat K r i [Step.compL] o)
    (k := .idents [w.length] (discLetters Cat r.program c.1).length none) hent (by simp)
  obtain ⟨pos₃, w₃, q₃, he₃, hp₃⟩ := port_entry' (q := [Step.tens_l])
    (oT := Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
    (k := .idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 none) hent (by simp)
  obtain ⟨pos₄, w₄, q₄, he₄, hp₄⟩ := port_entry' (q := [Step.tens_r, Step.tens_l])
    (oT := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
    (k := .cup (Cat.flatW (r.program.word p)).length 0) hent (by simp)
  obtain ⟨pos₅, w₅, q₅, he₅, hp₅⟩ := port_entry' (q := [Step.tens_r, Step.tens_r])
    (oT := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
    (k := .idents (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2)) 0 none) hent (by simp)
  rw [hoL] at he₁ he₂
  rw [hoR1] at he₃
  rw [hoR2] at he₄
  rw [hoR3] at he₅
  have hf : flatten Cat r.program (𝐭𝐏 c w) = .tensor (𝐀𝐩 c w) (.tensor (𝐂𝐩) (𝐁𝐩 c w)) := rfl
  have hsub : compressedSub (𝐜𝐃) Pth = some (flatten Cat r.program (𝐭𝐏 c w)) :=
    compressedSub_flatten (Cat := Cat) (ws := r.program) (Section14Composite.KeptAt.sub hkept)
  have hbase : ∀ q, compressedBase (𝐜𝐃) (Pth ++ q) 0 =
      compressedBase (flatten Cat r.program (𝐭𝐏 c w)) q (compressedBase (𝐜𝐃) Pth 0) :=
    fun q => compressedBase_append_of _ _ _ _ _ hsub
  rw [hf] at hD hbase
  have hb₁ : compressedBase (𝐜𝐃) (pos₁ ++ q₁) 0 = compressedBase (𝐜𝐃) Pth 0 := by
    rw [hp₁, hbase]; simp [compressedBase]
  have hb₂ : compressedBase (𝐜𝐃) (pos₂ ++ q₂) 0 =
      compressedBase (𝐜𝐃) Pth 0 + leafCount (𝐀𝐩 c w) + leafCount (𝐂𝐩) := by
    rw [hp₂, hbase]; simp [compressedBase, Nat.add_assoc]
  have hb₃ : compressedBase (𝐜𝐃) (pos₃ ++ q₃) 0 = compressedBase (𝐜𝐃) Pth 0 := by
    rw [hp₃, hbase]; simp [compressedBase]
  have hb₄ : compressedBase (𝐜𝐃) (pos₄ ++ q₄) 0 = compressedBase (𝐜𝐃) Pth 0 + leafCount (𝐀𝐩 c w) := by
    rw [hp₄, hbase]; simp [compressedBase]
  have hb₅ : compressedBase (𝐜𝐃) (pos₅ ++ q₅) 0 =
      compressedBase (𝐜𝐃) Pth 0 + leafCount (𝐀𝐩 c w) + leafCount (𝐂𝐩) := by
    rw [hp₅, hbase]; simp [compressedBase, Nat.add_assoc]
  -- reading the target of the local tensor
  have hlenA : ∀ o', (runTgt (𝐖) (𝐀𝐩 c w) o').length = (𝐋 (𝐀𝐩 c w)).length := fun o' => length_runTgt_outL _ o'
  have hlenC : ∀ o', (runTgt (𝐖) (𝐂𝐩) o').length = (𝐋 (𝐂𝐩)).length := fun o' => length_runTgt_outL _ o'
  have hreadA : ∀ j, j < (discLetters Cat r.program c.1).length →
      ((runTgt (𝐖) (.tensor (𝐀𝐩 c w) (.tensor (𝐂𝐩) (𝐁𝐩 c w))) (compressedBase (𝐜𝐃) Pth 0))[j]?).map Prod.fst =
        some (compressedBase (𝐜𝐃) Pth 0 + j, 0) := by
    intro j hj
    simp only [runTgt]
    rw [List.getElem?_append_left (by rw [hlenA, hlA]; exact hj)]
    exact runTgt_idPorts_leafPorts _ hLt _ j (by rw [List.length_take]; omega)
  have hreadB : ∀ j, j < (w.drop (discLetters Cat r.program c.1).length).length →
      ((runTgt (𝐖) (.tensor (𝐀𝐩 c w) (.tensor (𝐂𝐩) (𝐁𝐩 c w))) (compressedBase (𝐜𝐃) Pth 0))[(𝐋 (𝐀𝐩 c w)).length +
        ((𝐋 (𝐂𝐩)).length + j)]?).map Prod.fst =
        some (compressedBase (𝐜𝐃) Pth 0 + leafCount (𝐀𝐩 c w) + leafCount (𝐂𝐩) + j, 0) := by
    intro j hj
    simp only [runTgt]
    rw [List.getElem?_append_right (by rw [hlenA]; omega), hlenA, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [hlenC]; omega), hlenC, Nat.add_sub_cancel_left]
    exact runTgt_idPorts_leafPorts _ hLd _ j hj
  have hwsplit : w.map P.X.letterOf = (w.take (discLetters Cat r.program c.1).length).map P.X.letterOf ++
      (w.drop (discLetters Cat r.program c.1).length).map P.X.letterOf := by
    rw [← List.map_append, List.take_append_drop]
  have hOB : 𝐎 (𝐁𝐩 c w) = wordPerm T.σ ((w.drop (discLetters Cat r.program c.1).length).map P.X.letterOf) := by
    unfold outPC; rw [hLB]
  have hOA : 𝐎 (𝐀𝐩 c w) = wordPerm T.σ ((w.take (discLetters Cat r.program c.1).length).map P.X.letterOf) := by
    unfold outPC; rw [hLA]
  -- the identity of the node
  have hE1 : 𝐄𝐒 (.identity (Cat.flatAddr r.program q, false)) o lT := by
    refine Record.entSim_of_tgtRead (IsIdTree.identity _) hD ?_
    intro j x a _ hj ha
    have ha' : (T.word (w.map P.X.letterOf) (leftLift T.σ (w.map P.X.letterOf) lT))[j]? = some a := by
      simpa only [outPC, outLettersC, hpw, permLift, leftLift] using ha
    have hjw : j < w.length := by
      simpa [LiftedLetters.length_word] using (List.getElem?_eq_some_iff.mp ha').1
    have hxj : x = (o, j) := by
      simp only [runTgt, hpw, lettersAt, List.getElem?_map, List.getElem?_range hjw, Option.map_some,
        Option.some.injEq] at hj
      exact hj.symm
    subst hxj
    by_cases hjm : j < (discLetters Cat r.program c.1).length
    · have hM : 𝐌 (o, j) = (compressedBase (𝐜𝐃) Pth 0 + j, 0) := by
        refine letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext _ hap he₁ ?_
        simp [letterAtEntry, hb₁, identsLetter, hjw, winOK, hjm]
      refine ⟨j, by rw [hM]; exact hreadA j hjm, ?_⟩
      rw [typedTgt_tensor_left _ _ _ (by rw [hlA]; exact hjm), outPC_tensor, hOC, mul_one, hOB, hOA, hLA]
      have hs := typedWord_seg T [] ((w.take (discLetters Cat r.program c.1).length).map P.X.letterOf)
        ((w.drop (discLetters Cat r.program c.1).length).map P.X.letterOf) lT j (by simp; omega)
      rw [List.nil_append, ← hwsplit, List.length_nil, Nat.zero_add, ha'] at hs
      simpa only [permLift, leftLift] using hs.symm
    · have hM : 𝐌 (o, j) = (compressedBase (𝐜𝐃) Pth 0 + leafCount (𝐀𝐩 c w) + leafCount (𝐂𝐩) +
          (j - (discLetters Cat r.program c.1).length), 0) := by
        refine letterMapD'_eq_of_apart Cat K r leg cands ext extMap hext _ hap he₂ ?_
        simp [letterAtEntry, hb₂, identsLetter, hjw, winOK, Nat.le_of_not_lt hjm]
      refine ⟨(𝐋 (𝐀𝐩 c w)).length + ((𝐋 (𝐂𝐩)).length + (j - (discLetters Cat r.program c.1).length)),
        by rw [hM]; exact hreadB _ (by rw [List.length_drop]; omega), ?_⟩
      rw [typedTgt_tensor_right _ _ _ (by rw [outLettersC, List.length_append, hLB]; simp; omega),
        typedTgt_tensor_right _ _ _ (by rw [hLB]; simp; omega), hOB, hLB]
      have hs := typedWord_seg T ((w.take (discLetters Cat r.program c.1).length).map P.X.letterOf)
        ((w.drop (discLetters Cat r.program c.1).length).map P.X.letterOf) [] lT
        (j - (discLetters Cat r.program c.1).length) (by simp; omega)
      rw [List.append_nil, ← hwsplit, List.length_map, List.length_take, Nat.min_eq_left hmw,
        Nat.add_sub_cancel' (Nat.le_of_not_lt hjm), ha', leftLift_nil] at hs
      simpa only [permLift, leftLift] using hs.symm
  -- the identities of the first part
  have hE2 : 𝐄𝐒 (Cat.idPorts r.program (Cat.ports r.program c.1)) (o + 1)
      (permLift (𝐎 (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program c.2))))
        lT) := by
    refine Record.entSim_of_tgtRead (IsIdTree.idPorts Cat r.program _) hD ?_
    intro j x a _ hj ha
    have hjl : j < (𝐋 (Cat.idPorts r.program (Cat.ports r.program c.1))).length := by
      simpa [LiftedLetters.length_word] using (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨h1, h2⟩ := identsLetter_tgt Cat r.program _ _ j z hz
    have hM := letterMapD'_idents_apart (extMap := extMap) (cD := 𝐜𝐃) hext hap he₃ hb₃ h1 h2
    have hjm : j < (discLetters Cat r.program c.1).length := by rw [hL1, List.length_map] at hjl; exact hjl
    refine ⟨j, by rw [hM]; exact hreadA j hjm, ?_⟩
    rw [← hgf, ← hOgf, typedTgt_tensor_left _ _ _ hjl]
    exact ha
  -- the identities of the rest
  have hE5 : 𝐄𝐒 (Cat.idPorts r.program (Cat.ports r.program c.2))
      (o + 1 + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) + 1) lT := by
    refine Record.entSim_of_tgtRead (IsIdTree.idPorts Cat r.program _) hD ?_
    intro j x a _ hj ha
    have hjl : j < (𝐋 (Cat.idPorts r.program (Cat.ports r.program c.2))).length := by
      simpa [LiftedLetters.length_word] using (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨h1, h2⟩ := identsLetter_tgt Cat r.program _ _ j z hz
    have hM := letterMapD'_idents_apart (extMap := extMap) (cD := 𝐜𝐃) hext hap he₅ hb₅ h1 h2
    have hjd : j < (w.drop (discLetters Cat r.program c.1).length).length := by
      rw [hL2, List.length_map, hlen2] at hjl; exact hjl
    refine ⟨(𝐋 (𝐀𝐩 c w)).length + ((𝐋 (𝐂𝐩)).length + j), by rw [hM]; exact hreadB j hjd, ?_⟩
    rw [← hgf, ← hOgf, ← h1eq, ← hCeq,
      typedTgt_tensor_right _ _ _ (by
        have := hjl; simp only [outLettersC, List.length_append] at this ⊢; omega),
      typedTgt_tensor_right _ _ _ hjl]
    exact ha
  -- the cup
  have hE4 : 𝐄𝐒 (.cup (Cat.flatAddr r.program p, false))
      (o + 1 + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)))
      (permLift (𝐎 (Cat.idPorts r.program (Cat.ports r.program c.2))) lT) := by
    have hOB2 : 𝐎 (Cat.idPorts r.program (Cat.ports r.program c.2)) = 𝐎 (𝐁𝐩 c w) := by
      unfold outPC; rw [h2eq]
    have hD4 := hD.tens_r.tens_l
    rw [← hOB2] at hD4
    refine Record.entSim_cupLeaf hσ hdualL hds hX hwd hD4 fun k _ hk => ?_
    have := letterMapD'_cup_apart (extMap := extMap) (cD := 𝐜𝐃) hext hap he₄ hb₄ (Nat.zero_le k) (by omega)
    simpa using this
  rw [hx']
  exact Record.entSim_comp hE1 (Record.entSim_tensor hE2 (Record.entSim_tensor hE4 hE5))

end SymPlGH.Paper.Section14Record
