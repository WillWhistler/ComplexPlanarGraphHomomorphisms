module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesBendTurns
public import SymPlGH.Even.Direct.Cut.CutRunTyping

/-!
# The typing of the values of `D⁺` at the lifts (Section 14.10, Lemma 14.47; Lemma 14.37)

A bijection of the positions that follows the list of a value from a typed letter `T.lo l a` to a typed letter `x'`
carries the sort of the first to the sort of the second; the sort of `x'` is the sort of `T.lo (l * t⁻¹) a`, `t` the
twist of the value (`follows_listHom_sort`). So the twists of the members and of the decorations of `D⁺` type the ports
of its read bends at the lifts of their turn coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Sorts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)

/-- **A bijection following the list of a value carries the sort of a typed letter by the twist of the value.** -/
theorem follows_listHom_sort (hpos : ∀ a, 0 < readers a) {φ : Equiv.Perm ℕ}
    {v : RT.Perms ⋊[actHom hτ.act hτ.mul] H} {l : H} {a : Fin R₀.letters} {x' : Fin RT.letters}
    (h : Follows φ (listHom hτ.act hτ.mul v) (T.lo l a) x') :
    RT.letterSort x' = RT.letterSort (T.lo (l * v.right⁻¹) a) := by
  have hi : 0 < RT.readerCount (T.lo l a) := by rw [hreaders]; exact hpos a
  have h0 : 0 < RT.slots (RT.letterSort (T.lo l a)) := by have := RT.readerCount_eq_slots (T.lo l a); omega
  obtain ⟨hn', e⟩ := h 0 h0
  have e1 := congrArg Sigma.fst e
  rw [listHom_apply, Equiv.Perm.mul_apply] at e1
  have e2 : (RT.slotSigma v.left (τ v.right ⟨RT.letterSort (T.lo l a), ⟨0, h0⟩⟩)).1 =
      (τ v.right ⟨RT.letterSort (T.lo l a), ⟨0, h0⟩⟩).1 := rfl
  rw [e2, hτ.sortMap_spec, hτ.sortMap_letterSort v.right l a ⟨0, hi⟩] at e1
  exact e1.symm

end Sorts

section Lifts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H)

theorem offset_mem_wordNodesFrom {c : CExpr R₀.signature} {off o : ℕ} {e : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c off o) : off ≤ e.1 ∧ e.1 < off + nWord c := by
  have h := offsets_wordNodesFrom c off o
  have hm : e.1 ∈ (wordNodesFrom c off o).map Prod.fst := List.mem_map_of_mem he
  rw [h, List.mem_range'_1] at hm
  exact hm

/-- **The right lift of a word node is the lift of its leaf**: the lifts of the word nodes (`wordLiftsC`) and the lifts
of the leaves (`leafInfo`) are read along the expression alike. -/
theorem mem_leafInfo_of_wordNodes : ∀ (ρ : H) (c : CExpr R₀.signature) (off o : ℕ),
    ∀ e ∈ wordNodesFrom c off o,
      (e.2.1, e.2.2, (wordLiftsC outP ρ c).getD (e.1 - off) 1) ∈ leafInfo (outP := outP) ρ c o
  | ρ, .comp f g, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_append] at he
      show _ ∈ leafInfo (outP := outP) ρ f o ++ leafInfo (outP := outP) ρ g (o + leafCount f)
      have hl := length_wordLiftsC outP ρ f
      have hw : wordLiftsC outP ρ (.comp f g) = wordLiftsC outP ρ f ++ wordLiftsC outP ρ g := rfl
      rw [hw]
      rcases he with he | he
      · have hb := offset_mem_wordNodesFrom he
        rw [List.getD_append _ _ _ _ (by omega)]
        exact List.mem_append_left _ (mem_leafInfo_of_wordNodes ρ f off o e he)
      · have hb := offset_mem_wordNodesFrom he
        rw [List.getD_append_right _ _ _ _ (by omega), hl,
          show e.1 - off - nWord f = e.1 - (off + nWord f) by omega]
        exact List.mem_append_right _ (mem_leafInfo_of_wordNodes ρ g _ _ e he)
  | ρ, .tensor f g, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_append] at he
      show _ ∈ leafInfo (outP := outP) (permLift (outP g) ρ) f o ++ leafInfo (outP := outP) ρ g (o + leafCount f)
      have hl := length_wordLiftsC outP ((outP g)⁻¹ * ρ) f
      have hw : wordLiftsC outP ρ (.tensor f g) = wordLiftsC outP ((outP g)⁻¹ * ρ) f ++ wordLiftsC outP ρ g := rfl
      rw [hw]
      rcases he with he | he
      · have hb := offset_mem_wordNodesFrom he
        rw [List.getD_append _ _ _ _ (by omega)]
        exact List.mem_append_left _ (mem_leafInfo_of_wordNodes _ f off o e he)
      · have hb := offset_mem_wordNodesFrom he
        rw [List.getD_append_right _ _ _ _ (by omega), hl,
          show e.1 - off - nWord f = e.1 - (off + nWord f) by omega]
        exact List.mem_append_right _ (mem_leafInfo_of_wordNodes ρ g _ _ e he)
  | ρ, .table _ _ _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [leafInfo, wordLiftsC]
  | ρ, .identity _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [leafInfo, wordLiftsC]
  | ρ, .cup _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [leafInfo, wordLiftsC]
  | ρ, .cap _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      simp [leafInfo, wordLiftsC]
  | _, .occ _, _, _, _, he => by simp [wordNodesFrom] at he
  | _, .read _, _, _, _, he => by simp [wordNodesFrom] at he
  | _, .select _, _, _, _, he => by simp [wordNodesFrom] at he

end Lifts

section BendLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram}

/-- **The typed letters of a letter of a read cup**: the letter `i` of its target, typed at the permutation of the
letters before it times the left lift of the target. -/
theorem cupLetter_sort (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (ρ : H) (c : CExpr R₀.signature) {o : ℕ} {ρo : H}
    {q : ℕ × Bool} (he : (o, .cup q, ρo) ∈ leafInfo (outP := outP) ρ c 0) {i : ℕ}
    (hi : i < (outLettersC X ws (.cup q)).length) {a' : Fin RT.letters}
    (ha' : LeafEntry T inProgram outP X ws ρ c 0 ((runTgt ws (.cup (S := R₀.signature) q) o).getD i letDflt).1 a') :
    RT.letterSort a' = RT.letterSort (T.lo (wordPerm T.σ ((outLettersC X ws (.cup q)).take i) *
      leftLift T.σ (outLettersC X ws (.cup q)) ρo) (outLettersC X ws (.cup q))[i]) := by
  have hlen : (runTgt ws (.cup (S := R₀.signature) q) o).length = (outLettersC X ws (.cup q)).length := by
    simp [runTgt, lettersAt, outLettersC, length_dualWord]
  have hw := getElem?_word (T := T) (outLettersC X ws (.cup q)) (permLift (outP (.cup q)) ρo) i
  rw [List.getElem?_eq_getElem hi, Option.map_some] at hw
  have hcan : LeafEntry T inProgram outP X ws ρ c 0 ((runTgt ws (.cup (S := R₀.signature) q) o).getD i letDflt).1
      (T.lo (wordPerm T.σ ((outLettersC X ws (.cup q)).take i) * permLift (outP (.cup q)) ρo)
        (outLettersC X ws (.cup q))[i]) := by
    refine ⟨_, he, i, Or.inr ⟨?_, hw⟩⟩
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hi), Option.map_some, List.getD_eq_getElem _ _ (by
      rw [hlen]; exact hi)]
  rw [leafEntry_sort hin hout hσ hdualL hds ρ c 0 ha' hcan, hout]
  rfl

/-- **The typed letters of a letter of a read cap**: the letter `i` of its source, typed at the permutation of the
letters before it times the left lift of the source. -/
theorem capLetter_sort (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (hout : ∀ s, outP s = wordPerm T.σ (outLettersC X ws s))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (ρ : H) (c : CExpr R₀.signature) {o : ℕ} {ρo : H}
    {q : ℕ × Bool} (he : (o, .cap q, ρo) ∈ leafInfo (outP := outP) ρ c 0) {i : ℕ}
    (hi : i < (inLettersC X ws (.cap q)).length) {a' : Fin RT.letters}
    (ha' : LeafEntry T inProgram outP X ws ρ c 0 ((runSrc ws (.cap (S := R₀.signature) q) o).getD i letDflt).1 a') :
    RT.letterSort a' = RT.letterSort (T.lo (wordPerm T.σ ((inLettersC X ws (.cap q)).take i) *
      leftLift T.σ (inLettersC X ws (.cap q)) ρo) (inLettersC X ws (.cap q))[i]) := by
  have hlen : (runSrc ws (.cap (S := R₀.signature) q) o).length = (inLettersC X ws (.cap q)).length := by
    simp [runSrc, lettersAt, inLettersC, length_dualWord]
  have hw := getElem?_word (T := T) (inLettersC X ws (.cap q)) (permLift (inProgram (.cap q)) ρo) i
  rw [List.getElem?_eq_getElem hi, Option.map_some] at hw
  have hcan : LeafEntry T inProgram outP X ws ρ c 0 ((runSrc ws (.cap (S := R₀.signature) q) o).getD i letDflt).1
      (T.lo (wordPerm T.σ ((inLettersC X ws (.cap q)).take i) * permLift (inProgram (.cap q)) ρo)
        (inLettersC X ws (.cap q))[i]) := by
    refine ⟨_, he, i, Or.inl ⟨?_, hw⟩⟩
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hi), Option.map_some, List.getD_eq_getElem _ _ (by
      rw [hlen]; exact hi)]
  rw [leafEntry_sort hin hout hσ hdualL hds ρ c 0 ha' hcan, hin]
  rfl

/-- **A typed letter of a letter of a leaf is a lifted letter.** -/
theorem leafEntry_lo {ρ : H} {c : CExpr R₀.signature} {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}
    (h : LeafEntry T inProgram outP X ws ρ c o x a) : ∃ l b, a = T.lo l b := by
  obtain ⟨e, -, k, h⟩ := h
  rcases h with ⟨-, hw⟩ | ⟨-, hw⟩
  · rw [getElem?_word] at hw
    obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.mp hw
    exact ⟨_, b, hb.symm⟩
  · rw [getElem?_word] at hw
    obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.mp hw
    exact ⟨_, b, hb.symm⟩

end BendLetters

section PlusLetters

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  (hflat : Cat.flat r.program = flatD wl r.program)

include hflat in
/-- **The letters of a decorated port of a flattened node** are those of its port in the other orientation. -/
theorem letters_decoWordAt_plus (Pe : DecoProgram) {X : ℕ} (hX : X < Cat.n0 r.program) (b : Bool) :
    (decoWordAt (Record.plusDecoProgram Cat wl K r ++ Pe) X b).map Prod.fst =
      portWordAt (Record.tws Cat K r) (X, !b) := by
  have hXl := lt_length_plusDeco Cat wl K r hflat hX
  have hw : ((Record.plusDecoProgram Cat wl K r ++ Pe).word X).map Prod.fst = (Record.tws Cat K r).word X := by
    rw [DecoProgram.word_append _ _ hXl, word_eraseDecorated, eraseDecorated_recordPlusDeco Cat wl K r hflat]
    rfl
  rw [fst_decoWordAt, hw]
  cases b <;> rfl

end PlusLetters

section PlusTyping

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  (hflat : Cat.flat r.program = flatD wl r.program)

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tl : Letter → G → Letter)
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

include hflat in
/-- **The twists of the member and of the decorations of a turn slot of a read bend type its letter at its start**: a typed letter `u` with the label and the decorations of the datum at the turn slot `i` of a read
bend of `D⁺`, whose sort is the sort of the letter carrying the slot, is typed at its start by the twist of the member
of the bend, when the twists are those of the values of the members and of the decorations and the start of every label
has the sort of the reader of its variable. -/
theorem typedAtStart_bend (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a) (hpos : ∀ a, 0 < P.R.readerCount a)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (M : ℕ) (Pe : DecoProgram)
    (lifts : List (List G)) (st : ℕ × ℕ → G × Fin P.R.letters) (tw : ℕ → G) (loT : Letter → Fin RT.letters)
    (hst : ∀ x₀ (lab : ℕ × ℕ) a, (x₀, lab.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      RT.letterSort (TL.lo (st lab).1 (st lab).2) = RT.letterSort a)
    {off o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} {bb : Bool}
    (he : (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hb : (e = .cup q ∧ bb = q.2) ∨ (e = .cap q ∧ bb = !q.2)) (hX : q.1 < Cat.n0 r.program)
    (hfl : isLitNode (Cat.plusProgram r.program) q.1 = false) {C : Chain} (hC : Record.chainOfF Cat K r q.1 = some C)
    (hN : NamesAt Cat wl K r TL hτ code passes y startVal q.1) {i : ℕ} {x : ℕ × ℕ}
    (hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o e x i)
    (htwM : tw (off + M) = (Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩).right)
    {t : DecoLetter}
    (ht : (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) (off, o, e))[i]? = some (.inl (off + M, t)))
    (htwD : ∀ h ∈ t.2.2.map (decoOfAddr G (Record.plusDecoProgram Cat wl K r ++ Pe)),
      tw h = (Record.decoValD Cat K TL hτ code r y startVal h).right)
    (u : DecoLetter) (hlab : u.2.1 = t.2.1) (hdec : u.2.2 = t.2.2.map (decoOfAddr G (Record.plusDecoProgram Cat wl K r ++ Pe)))
    (hu : ∀ a', LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x a' → RT.letterSort a' = RT.letterSort (loT u.1)) :
    CutGraph.TypedAtStart (T := TL) (loT := loT) st (tw (off + M)) (DecoLetter.erase u, (u.2.2.map tw).prod) := by
  obtain ⟨t', ht', x₀, hv, hch⟩ := bendTurn_chain Cat wl K r hflat TL hτ code passes tl tabTurns htr hcov htyp hpass
    hσ hdualL hds hspec hmate hdual hreaders₀ y startVal M Pe lifts he hb hX hfl hC hN hx
  rw [ht'] at ht
  have htt : t' = t := by
    simp only [Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at ht
    exact ht
  subst htt
  obtain ⟨s, -, a, a', ha, ha', -, hf⟩ := hch
  obtain ⟨la, aa, rfl⟩ := leafEntry_lo ha
  set V := Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩ *
    Record.decoProd Cat K r TL hτ code y startVal
      (t'.2.2.map (decoOfAddr G (Record.plusDecoProgram Cat wl K r ++ Pe))) with hV
  have hF := follows_listHom_sort hτ hpos hf
  have hsa := hst x₀ t'.2.1 _ hv ha
  have hS := letterSort_mul_right_congr hτ hpos V.right⁻¹ hsa
  have hVr : tw (off + M) * (u.2.2.map tw).prod = V.right := by
    rw [hV, SemidirectProduct.mul_right, htwM]
    congr 1
    unfold Record.decoProd
    rw [hdec, List.map_congr_left htwD, ← SemidirectProduct.rightHom_eq_right, map_list_prod, List.map_map,
      List.map_map, List.map_map]
    rfl
  show RT.letterSort (TL.lo ((st u.2.1).1 * (tw (off + M) * (u.2.2.map tw).prod)⁻¹) (st u.2.1).2) =
    RT.letterSort (loT u.1)
  rw [hlab, hVr, hS, ← hF]
  exact hu a' ha'

theorem headD_eq_getD_zero {α : Type} (l : List α) (d : α) : l.headD d = l.getD 0 d := by cases l <;> rfl

/-- The left lift of a word at a right lift, split after a prefix. -/
theorem lift_split {n : ℕ} (σ : Fin n → G) (Lb : List (Fin n)) (m k : ℕ) (ρ : G) :
    wordPerm σ ((Lb.drop m).take k) * leftLift σ (Lb.drop m) ρ = wordPerm σ (Lb.take (m + k)) * leftLift σ Lb ρ := by
  have h1 : Lb.take (m + k) = Lb.take m ++ (Lb.drop m).take k := List.take_add ..
  have h2 : leftLift σ Lb ρ = leftLift σ (Lb.take m) (leftLift σ (Lb.drop m) ρ) := by
    rw [← leftLift_append, List.take_append_drop]
  rw [h1, h2, wordPerm_append]
  unfold leftLift
  group

include hflat in
/-- **The ports of a read cup of `D⁺` on a node that is no literal letter are typed at the lifts of its turn
coordinates** by the twists of the member and of the decorations. -/
theorem typedSelL_cup (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a) (hpos : ∀ a, 0 < P.R.readerCount a)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (M : ℕ) (Pe : DecoProgram)
    (lifts : List (List G)) (st : ℕ × ℕ → G × Fin P.R.letters) (tw : ℕ → G) (loT : Letter → Fin RT.letters)
    (hst : ∀ x₀ (lab : ℕ × ℕ) a, (x₀, lab.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      RT.letterSort (TL.lo (st lab).1 (st lab).2) = RT.letterSort a)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (P.X.letterOf x))
    {off o : ℕ} {q : ℕ × Bool} (he : (off, o, .cup q) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hX : q.1 < Cat.n0 r.program) (hfl : isLitNode (Cat.plusProgram r.program) q.1 = false) {C : Chain}
    (hC : Record.chainOfF Cat K r q.1 = some C) (hN : NamesAt Cat wl K r TL hτ code passes y startVal q.1)
    (htwM : tw (off + M) = (Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩).right)
    (htwD : ∀ h, tw h = (Record.decoValD Cat K TL hτ code r y startVal h).right) {ρe : G}
    (hρe : (o, .cup q, ρe) ∈ leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0)
    (hls : lifts.getD off [] = posLifts TL (outLettersC P.X (Record.tws Cat K r) (.cup q)) ρe) :
    TypedSelL TL P.X.letterOf st tw (Record.plusDecoProgram Cat wl K r ++ Pe)
      (((renameMembers (· + M) (Record.plusTurnsR Cat wl K r)).lookup off).getD (.lit [])) (lifts.getD off []) := by
  have hsortR : ∀ (l₁ l₂ : G) (a b : Fin P.R.letters) (v : G),
      RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
        RT.letterSort (TL.lo (l₁ * v) a) = RT.letterSort (TL.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  rw [lookup_plusTurnsR_bend Cat wl K r M he (Or.inl ⟨rfl, rfl⟩) hfl]
  set P0 := Record.plusDecoProgram Cat wl K r ++ Pe with hP0
  set n := Record.flen Cat K r q.1 with hn
  set Lb := outLettersC P.X (Record.tws Cat K r) (.cup q) with hLb
  set ls := lifts.getD off [] with hls'
  have hXl := lt_length_plusDeco Cat wl K r hflat hX
  have hlenP : P0.len q.1 = n := by
    show (P0.word q.1).length = n
    rw [DecoProgram.word_append _ _ hXl, length_word_plusDeco Cat wl K r hflat]
  have hpw : (portWordAt (Record.tws Cat K r) q).length = n := by
    unfold portWordAt
    split
    · exact length_dualWord _
    · rfl
  have hLbe : Lb = (portWordAt (Record.tws Cat K r) q).map P.X.letterOf ++
      (WordNode.dualWord (portWordAt (Record.tws Cat K r) q)).map P.X.letterOf := by
    simp [hLb, outLettersC, List.map_append]
  have hLbl : Lb.length = n + n := by rw [hLbe]; simp [hpw, length_dualWord]
  have hlet0 : ((decoWordAt P0 q.1 (!q.2)).map Prod.fst).map P.X.letterOf = Lb.take n := by
    rw [letters_decoWordAt_plus Cat wl K r hflat Pe hX, Bool.not_not, hLbe, List.take_left' (by simp [hpw])]
  have hlet1 : ((decoWordAt P0 q.1 q.2).map Prod.fst).map P.X.letterOf = Lb.drop n := by
    rw [letters_decoWordAt_plus Cat wl K r hflat Pe hX, hLbe, List.drop_left' (by simp [hpw])]
    obtain ⟨q1, q2⟩ := q
    cases q2
    · rfl
    · simp [portWordAt, SymPlGH.Record.Direct.dualWord_dualWord]
  have hlen0 : (decoWordAt P0 q.1 (!q.2)).length = n := by rw [length_decoWordAt]; exact hlenP
  have hlen1 : (decoWordAt P0 q.1 q.2).length = n := by rw [length_decoWordAt]; exact hlenP
  -- the datum and the typing condition at a coordinate
  have key : ∀ (b : Bool) (l : G) (i k : ℕ) (hk : k < n) (hi : i < n + n),
      (if i < n then !q.2 else q.2) = b → (if i < n then i else i - n) = k →
      wordPerm TL.σ ((((decoWordAt P0 q.1 b).take k).map Prod.fst).map P.X.letterOf) * l =
        wordPerm TL.σ (Lb.take i) * leftLift TL.σ Lb ρe →
      P.X.letterOf ((decoWordAt P0 q.1 b)[k]'(by rw [length_decoWordAt, hlenP]; exact hk)).1 =
        Lb[i]'(by rw [hLbl]; exact hi) →
      CutGraph.TypedAtStart (T := TL) (loT := loT) st (tw (off + M))
        (DecoLetter.erase ((typedDecoWordAt TL P.X.letterOf tl (decoWordAt P0 q.1 b) l)[k]'(by
          rw [length_typedDecoWordAt, length_decoWordAt, hlenP]; exact hk)),
        ((((typedDecoWordAt TL P.X.letterOf tl (decoWordAt P0 q.1 b) l)[k]'(by
          rw [length_typedDecoWordAt, length_decoWordAt, hlenP]; exact hk)).2.2.map tw).prod)) := by
    intro b l i k hk hi hb hik hlift hletter
    have hkw : k < (decoWordAt P0 q.1 b).length := by rw [length_decoWordAt, hlenP]; exact hk
    rw [CutGraph.getElem_typedDecoWordAt (T := TL) (lo := P.X.letterOf) (tl := tl) _ l k hkw]
    obtain ⟨t, ht, hlab, hdec⟩ := selDataL_cupSegs TL P.X.letterOf tl hreaders₀ hmate hdual P0 q.1 (off + M) q.2 ls
      (i := i) (by rw [hlenP]; exact hi)
    rw [hlenP, hb, hik] at hlab hdec
    have hnode : (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        P0 (off, o, .cup q))[i]? = some (.inl (off + M, t)) := by
      unfold nodeData
      rw [lookup_plusTurnsR_bend Cat wl K r M he (Or.inl ⟨rfl, rfl⟩) hfl]
      exact ht
    have hrt : (runTgt (Record.tws Cat K r) (.cup (S := P.R.signature) q) o).length = n + n := by
      simp [runTgt, lettersAt, hpw]
    have hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) (fun _ _ _ => ([] : List (ℕ × ℕ))) o (.cup q)
        ((runTgt (Record.tws Cat K r) (.cup (S := P.R.signature) q) o).getD i letDflt).1 i :=
      Or.inl ⟨q, rfl, by rw [hrt]; exact hi, rfl⟩
    refine typedAtStart_bend Cat wl K r hflat TL hτ code passes tl (fun _ _ _ => []) htr hcov htyp hpass hσ hdualL hds hspec
      hmate hdual hreaders₀ hpos y startVal M Pe lifts st tw loT hst he (Or.inl ⟨rfl, rfl⟩) hX hfl hC hN hx htwM
      hnode (fun h _ => htwD h) _ ?_ ?_ ?_
    · show (decoWordAt P0 q.1 b)[k].2.1 = t.2.1
      rw [hlab, List.getD_eq_getElem _ _ hkw]
    · show (decoWordAt P0 q.1 b)[k].2.2 = _
      rw [hdec, List.getD_eq_getElem _ _ hkw]
    · intro a' ha'
      rw [cupLetter_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 _ hρe (by rw [hLbl]; exact hi) ha', hlo,
        ← hlift, ← hletter, List.map_take, List.map_take]
  have hl0 : 0 < n → ls.headD 1 = leftLift TL.σ Lb ρe := by
    intro hn0
    rw [hls, headD_eq_getD_zero, getD_posLifts TL _ _ (by omega), List.drop_zero]
  have hdrop : 0 < n → (ls.drop (decoSelLetters P.X.letterOf P0
      (DecoSel.ref q.1 (off + M) (!q.2) : DecoSel P.R ℕ)).length).headD 1 = leftLift TL.σ (Lb.drop n) ρe := by
    intro hn0
    have hd : (decoSelLetters P.X.letterOf P0 (DecoSel.ref q.1 (off + M) (!q.2) : DecoSel P.R ℕ)).length = n := by
      simp only [decoSelLetters, List.length_map, length_decoWordAt, hlenP]
    have hg : (ls.drop n).headD 1 = ls.getD n 1 := by
      rw [headD_eq_getD_zero]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
    rw [hd, hg, hls, getD_posLifts TL _ _ (by omega)]
  show TypesPort TL P.X.letterOf st tw P0 (q.1, !q.2) (ls.headD 1 * tw (off + M)) ∧
    (TypesPort TL P.X.letterOf st tw P0 (q.1, q.2)
      ((ls.drop (decoSelLetters P.X.letterOf P0 (DecoSel.ref q.1 (off + M) (!q.2) : DecoSel P.R ℕ)).length).headD 1 *
        tw (off + M)) ∧ True)
  refine ⟨?_, ?_, trivial⟩
  · rw [CutGraph.typesPort_iff_typedLetters st tw hsortR hlo hdual hsd hmate P0 q.1 (!q.2) _ (tw (off + M))]
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hk' : k < n := by rw [length_typedDecoWordAt, hlen0] at hk; exact hk
    refine key (!q.2) _ k k hk' (by omega) (by simp [hk']) (by simp [hk']) ?_ ?_
    · rw [hl0 (by omega), List.map_take, List.map_take, hlet0, List.take_take, Nat.min_eq_left hk'.le]
    · have := congrArg (fun w => w[k]?) hlet0
      simp only [List.getElem?_map, List.getElem?_take, hk', ↓reduceIte] at this
      rw [List.getElem?_eq_getElem (by rw [hlen0]; exact hk'), List.getElem?_eq_getElem (by omega)] at this
      simpa using this
  · rw [CutGraph.typesPort_iff_typedLetters st tw hsortR hlo hdual hsd hmate P0 q.1 q.2 _ (tw (off + M))]
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hk' : k < n := by rw [length_typedDecoWordAt, hlen1] at hk; exact hk
    refine key q.2 _ (n + k) k hk' (by omega) (by simp) (by simp) ?_ ?_
    · rw [hdrop (by omega), List.map_take, List.map_take, hlet1, lift_split]
    · have := congrArg (fun w => w[k]?) hlet1
      simp only [List.getElem?_map, List.getElem?_drop] at this
      rw [List.getElem?_eq_getElem (by rw [hlen1]; exact hk'), List.getElem?_eq_getElem (by omega)] at this
      simpa using this

include hflat in
/-- **The ports of a read cap of `D⁺` on a node that is no literal letter are typed at the lifts of its turn
coordinates** by the twists of the member and of the decorations. -/
theorem typedSelL_cap (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a) (hpos : ∀ a, 0 < P.R.readerCount a)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (M : ℕ) (Pe : DecoProgram)
    (lifts : List (List G)) (st : ℕ × ℕ → G × Fin P.R.letters) (tw : ℕ → G) (loT : Letter → Fin RT.letters)
    (hst : ∀ x₀ (lab : ℕ × ℕ) a, (x₀, lab.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      RT.letterSort (TL.lo (st lab).1 (st lab).2) = RT.letterSort a)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (P.X.letterOf x))
    {off o : ℕ} {q : ℕ × Bool} (he : (off, o, .cap q) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hX : q.1 < Cat.n0 r.program) (hfl : isLitNode (Cat.plusProgram r.program) q.1 = false) {C : Chain}
    (hC : Record.chainOfF Cat K r q.1 = some C) (hN : NamesAt Cat wl K r TL hτ code passes y startVal q.1)
    (htwM : tw (off + M) = (Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩).right)
    (htwD : ∀ h, tw h = (Record.decoValD Cat K TL hτ code r y startVal h).right) {ρe : G}
    (hρe : (o, .cap q, ρe) ∈ leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0)
    (hls : lifts.getD off [] = posLifts TL (inLettersC P.X (Record.tws Cat K r) (.cap q)) ρe) :
    TypedSelL TL P.X.letterOf st tw (Record.plusDecoProgram Cat wl K r ++ Pe)
      (((renameMembers (· + M) (Record.plusTurnsR Cat wl K r)).lookup off).getD (.lit [])) (lifts.getD off []) := by
  have hsortR : ∀ (l₁ l₂ : G) (a b : Fin P.R.letters) (v : G),
      RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
        RT.letterSort (TL.lo (l₁ * v) a) = RT.letterSort (TL.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  rw [lookup_plusTurnsR_bend Cat wl K r M he (Or.inr ⟨rfl, rfl⟩) hfl]
  set P0 := Record.plusDecoProgram Cat wl K r ++ Pe with hP0
  set n := Record.flen Cat K r q.1 with hn
  set Lb := inLettersC P.X (Record.tws Cat K r) (.cap q) with hLb
  set ls := lifts.getD off [] with hls'
  have hXl := lt_length_plusDeco Cat wl K r hflat hX
  have hlenP : P0.len q.1 = n := by
    show (P0.word q.1).length = n
    rw [DecoProgram.word_append _ _ hXl, length_word_plusDeco Cat wl K r hflat]
  have hpw : (portWordAt (Record.tws Cat K r) q).length = n := by
    unfold portWordAt
    split
    · exact length_dualWord _
    · rfl
  have hLbe : Lb = (WordNode.dualWord (portWordAt (Record.tws Cat K r) q)).map P.X.letterOf ++
      (portWordAt (Record.tws Cat K r) q).map P.X.letterOf := by
    simp [hLb, inLettersC, List.map_append]
  have hLbl : Lb.length = n + n := by rw [hLbe]; simp [hpw, length_dualWord]
  have hlet0 : ((decoWordAt P0 q.1 (!!q.2)).map Prod.fst).map P.X.letterOf = Lb.take n := by
    rw [letters_decoWordAt_plus Cat wl K r hflat Pe hX, hLbe, List.take_left' (by simp [hpw, length_dualWord])]
    obtain ⟨q1, q2⟩ := q
    cases q2
    · rfl
    · simp [portWordAt, SymPlGH.Record.Direct.dualWord_dualWord]
  have hlet1 : ((decoWordAt P0 q.1 (!q.2)).map Prod.fst).map P.X.letterOf = Lb.drop n := by
    rw [letters_decoWordAt_plus Cat wl K r hflat Pe hX, Bool.not_not, hLbe,
      List.drop_left' (by simp [hpw, length_dualWord])]
  have hlen0 : (decoWordAt P0 q.1 (!!q.2)).length = n := by rw [length_decoWordAt]; exact hlenP
  have hlen1 : (decoWordAt P0 q.1 (!q.2)).length = n := by rw [length_decoWordAt]; exact hlenP
  -- the datum and the typing condition at a coordinate
  have key : ∀ (b : Bool) (l : G) (i k : ℕ) (hk : k < n) (hi : i < n + n),
      (if i < n then !!q.2 else !q.2) = b → (if i < n then i else i - n) = k →
      wordPerm TL.σ ((((decoWordAt P0 q.1 b).take k).map Prod.fst).map P.X.letterOf) * l =
        wordPerm TL.σ (Lb.take i) * leftLift TL.σ Lb ρe →
      P.X.letterOf ((decoWordAt P0 q.1 b)[k]'(by rw [length_decoWordAt, hlenP]; exact hk)).1 =
        Lb[i]'(by rw [hLbl]; exact hi) →
      CutGraph.TypedAtStart (T := TL) (loT := loT) st (tw (off + M))
        (DecoLetter.erase ((typedDecoWordAt TL P.X.letterOf tl (decoWordAt P0 q.1 b) l)[k]'(by
          rw [length_typedDecoWordAt, length_decoWordAt, hlenP]; exact hk)),
        ((((typedDecoWordAt TL P.X.letterOf tl (decoWordAt P0 q.1 b) l)[k]'(by
          rw [length_typedDecoWordAt, length_decoWordAt, hlenP]; exact hk)).2.2.map tw).prod)) := by
    intro b l i k hk hi hb hik hlift hletter
    have hkw : k < (decoWordAt P0 q.1 b).length := by rw [length_decoWordAt, hlenP]; exact hk
    rw [CutGraph.getElem_typedDecoWordAt (T := TL) (lo := P.X.letterOf) (tl := tl) _ l k hkw]
    obtain ⟨t, ht, hlab, hdec⟩ := selDataL_cupSegs TL P.X.letterOf tl hreaders₀ hmate hdual P0 q.1 (off + M) (!q.2) ls
      (i := i) (by rw [hlenP]; exact hi)
    rw [hlenP, hb, hik] at hlab hdec
    have hnode : (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        P0 (off, o, .cap q))[i]? = some (.inl (off + M, t)) := by
      unfold nodeData
      rw [lookup_plusTurnsR_bend Cat wl K r M he (Or.inr ⟨rfl, rfl⟩) hfl]
      exact ht
    have hrt : (runSrc (Record.tws Cat K r) (.cap (S := P.R.signature) q) o).length = n + n := by
      simp [runSrc, lettersAt, hpw]
    have hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) (fun _ _ _ => ([] : List (ℕ × ℕ))) o (.cap q)
        ((runSrc (Record.tws Cat K r) (.cap (S := P.R.signature) q) o).getD i letDflt).1 i :=
      Or.inr (Or.inl ⟨q, rfl, by rw [hrt]; exact hi, rfl⟩)
    refine typedAtStart_bend Cat wl K r hflat TL hτ code passes tl (fun _ _ _ => []) htr hcov htyp hpass hσ hdualL hds hspec
      hmate hdual hreaders₀ hpos y startVal M Pe lifts st tw loT hst he (Or.inr ⟨rfl, rfl⟩) hX hfl hC hN hx htwM
      hnode (fun h _ => htwD h) _ ?_ ?_ ?_
    · show (decoWordAt P0 q.1 b)[k].2.1 = t.2.1
      rw [hlab, List.getD_eq_getElem _ _ hkw]
    · show (decoWordAt P0 q.1 b)[k].2.2 = _
      rw [hdec, List.getD_eq_getElem _ _ hkw]
    · intro a' ha'
      rw [capLetter_sort (fun _ => rfl) (fun _ => rfl) hσ hdualL hds 1 _ hρe (by rw [hLbl]; exact hi) ha', hlo,
        ← hlift, ← hletter, List.map_take, List.map_take]
  have hl0 : 0 < n → ls.headD 1 = leftLift TL.σ Lb ρe := by
    intro hn0
    rw [hls, headD_eq_getD_zero, getD_posLifts TL _ _ (by omega), List.drop_zero]
  have hdrop : 0 < n → (ls.drop (decoSelLetters P.X.letterOf P0
      (DecoSel.ref q.1 (off + M) (!!q.2) : DecoSel P.R ℕ)).length).headD 1 = leftLift TL.σ (Lb.drop n) ρe := by
    intro hn0
    have hd : (decoSelLetters P.X.letterOf P0 (DecoSel.ref q.1 (off + M) (!!q.2) : DecoSel P.R ℕ)).length = n := by
      simp only [decoSelLetters, List.length_map, length_decoWordAt, hlenP]
    have hg : (ls.drop n).headD 1 = ls.getD n 1 := by
      rw [headD_eq_getD_zero]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
    rw [hd, hg, hls, getD_posLifts TL _ _ (by omega)]
  show TypesPort TL P.X.letterOf st tw P0 (q.1, !!q.2) (ls.headD 1 * tw (off + M)) ∧
    (TypesPort TL P.X.letterOf st tw P0 (q.1, !q.2)
      ((ls.drop (decoSelLetters P.X.letterOf P0 (DecoSel.ref q.1 (off + M) (!!q.2) : DecoSel P.R ℕ)).length).headD 1 *
        tw (off + M)) ∧ True)
  refine ⟨?_, ?_, trivial⟩
  · rw [CutGraph.typesPort_iff_typedLetters st tw hsortR hlo hdual hsd hmate P0 q.1 (!!q.2) _ (tw (off + M))]
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hk' : k < n := by rw [length_typedDecoWordAt, hlen0] at hk; exact hk
    refine key (!!q.2) _ k k hk' (by omega) (by simp [hk']) (by simp [hk']) ?_ ?_
    · rw [hl0 (by omega), List.map_take, List.map_take, hlet0, List.take_take, Nat.min_eq_left hk'.le]
    · have := congrArg (fun w => w[k]?) hlet0
      simp only [List.getElem?_map, List.getElem?_take, hk', ↓reduceIte] at this
      rw [List.getElem?_eq_getElem (by rw [hlen0]; exact hk'), List.getElem?_eq_getElem (by omega)] at this
      simpa using this
  · rw [CutGraph.typesPort_iff_typedLetters st tw hsortR hlo hdual hsd hmate P0 q.1 (!q.2) _ (tw (off + M))]
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hk' : k < n := by rw [length_typedDecoWordAt, hlen1] at hk; exact hk
    refine key (!q.2) _ (n + k) k hk' (by omega) (by simp) (by simp) ?_ ?_
    · rw [hdrop (by omega), List.map_take, List.map_take, hlet1, lift_split]
    · have := congrArg (fun w => w[k]?) hlet1
      simp only [List.getElem?_map, List.getElem?_drop] at this
      rw [List.getElem?_eq_getElem (by rw [hlen1]; exact hk'), List.getElem?_eq_getElem (by omega)] at this
      simpa using this

end PlusTyping

section Nodes

variable {n : ℕ} {S : CouponSignature n}

theorem wordNodesC_eq : ∀ (c : CExpr S) (off o : ℕ), wordNodesC c = (wordNodesFrom c off o).map (·.2.2)
  | .comp f g, off, o => by
      simp only [wordNodesC, wordNodesFrom, List.map_append, ← wordNodesC_eq f, ← wordNodesC_eq g]
  | .tensor f g, off, o => by
      simp only [wordNodesC, wordNodesFrom, List.map_append, ← wordNodesC_eq f, ← wordNodesC_eq g]
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

/-- **The word node at an offset.** -/
theorem getD_wordNodesC {c : CExpr S} {e : ℕ × ℕ × CExpr S} (he : e ∈ wordNodesFrom c 0 0) (d : CExpr S) :
    (wordNodesC c).getD e.1 d = e.2.2 := by
  have hoff := offsets_wordNodesFrom c 0 0
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have h1 : ((wordNodesFrom c 0 0).map Prod.fst)[k]'(by simpa using hk) = k := by
    simp only [hoff, List.getElem_range']
    omega
  rw [List.getElem_map] at h1
  rw [h1, wordNodesC_eq c 0 0, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

end Nodes

section SlotLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (outP : CExpr R₀.signature → H)

/-- **The lifts of the turn coordinates of a read cup** are the lifts before its letters at its right lift. -/
theorem slotLifts_cup (hcup : ∀ w, X.cup w = some (readCup X.letterOf letterCup w)) (c : CExpr R₀.signature)
    {off o : ℕ} {q : ℕ × Bool} (he : (off, o, .cup q) ∈ wordNodesFrom c 0 0) :
    (slotLiftsC T X ws (turnCoords X letterCup ws) outP 1 c).getD off [] =
      posLifts T (outLettersC X ws (.cup q)) ((wordLiftsC outP 1 c).getD off 1) := by
  have hb := offset_mem_wordNodesFrom he
  rw [getD_slotLiftsC T X ws _ outP 1 c (by rw [← nWord_eq_wordCount]; simpa using hb.2),
    show off = (off, o, CExpr.cup q).1 from rfl, getD_wordNodesC he]
  exact nodeSlotLifts_readCup T X ws letterCup q (hcup _) _

/-- **The lifts of the turn coordinates of a read cap** are the lifts before its letters at its right lift. -/
theorem slotLifts_cap (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
    (hcap : ∀ w, X.cap w = some (readCap X.letterOf letterCap w))
    (hwc : ∀ w, readSlots (wordCap X.letterOf letterCap w) = []) (c : CExpr R₀.signature)
    {off o : ℕ} {q : ℕ × Bool} (he : (off, o, .cap q) ∈ wordNodesFrom c 0 0) :
    (slotLiftsC T X ws (turnCoords X letterCup ws) outP 1 c).getD off [] =
      posLifts T (inLettersC X ws (.cap q)) ((wordLiftsC outP 1 c).getD off 1) := by
  have hb := offset_mem_wordNodesFrom he
  rw [getD_slotLiftsC T X ws _ outP 1 c (by rw [← nWord_eq_wordCount]; simpa using hb.2),
    show off = (off, o, CExpr.cap q).1 from rfl, getD_wordNodesC he]
  exact nodeSlotLifts_readCap T X ws letterCup letterCap q (hcap _) (hwc _) _

end SlotLifts

section VarKinds

variable {n : ℕ} {S : CouponSignature n}

/-- **The variable of a reader letter is a reader variable of the expression**: its kind is a letter, below the number
of variables. -/
theorem varKinds_of_varLetters : ∀ (c : CExpr S) (vb o : ℕ) {x : ℕ × ℕ} {v : ℕ}, (x, v) ∈ varLetters c vb o →
    vb ≤ v ∧ v < vb + nVars c ∧ ∃ a, (CExpr.varKinds c)[v - vb]? = some (some a)
  | .comp f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      have hk : CExpr.varKinds (CExpr.comp f g) = CExpr.varKinds f ++ CExpr.varKinds g := rfl
      have hn : nVars (CExpr.comp f g) = nVars f + nVars g := by simp [nVars, hk]
      rw [hn, hk]
      rcases h with h | h
      · obtain ⟨h1, h2, a, ha⟩ := varKinds_of_varLetters f vb o h
        refine ⟨h1, by omega, a, ?_⟩
        rw [List.getElem?_append_left (by simpa [nVars] using (show v - vb < nVars f by omega))]
        exact ha
      · obtain ⟨h1, h2, a, ha⟩ := varKinds_of_varLetters g _ _ h
        refine ⟨by omega, by omega, a, ?_⟩
        rw [List.getElem?_append_right (by simp [nVars] at h1 ⊢; omega)]
        rw [show v - vb - (CExpr.varKinds f).length = v - (vb + nVars f) by simp [nVars]; omega]
        exact ha
  | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      have hk : CExpr.varKinds (CExpr.tensor f g) = CExpr.varKinds f ++ CExpr.varKinds g := rfl
      have hn : nVars (CExpr.tensor f g) = nVars f + nVars g := by simp [nVars, hk]
      rw [hn, hk]
      rcases h with h | h
      · obtain ⟨h1, h2, a, ha⟩ := varKinds_of_varLetters f vb o h
        refine ⟨h1, by omega, a, ?_⟩
        rw [List.getElem?_append_left (by simpa [nVars] using (show v - vb < nVars f by omega))]
        exact ha
      · obtain ⟨h1, h2, a, ha⟩ := varKinds_of_varLetters g _ _ h
        refine ⟨by omega, by omega, a, ?_⟩
        rw [List.getElem?_append_right (by simp [nVars] at h1 ⊢; omega)]
        rw [show v - vb - (CExpr.varKinds f).length = v - (vb + nVars f) by simp [nVars]; omega]
        exact ha
  | .read a, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨le_rfl, by simp [nVars, CExpr.varKinds], a, by simp [CExpr.varKinds]⟩
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, -, rfl⟩ := h
      exact ⟨by omega, by simp [nVars, CExpr.varKinds]; omega, ls[j], by simp [CExpr.varKinds, hj]⟩
  | .occ _, _, _, _, _, h => by simp [varLetters] at h
  | .identity _, _, _, _, _, h => by simp [varLetters] at h
  | .cup _, _, _, _, _, h => by simp [varLetters] at h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, h => by simp [varLetters] at h

end VarKinds

end SymPlGH.Paper.Section14Record
