module

public import SymPlGH.Paper.Section14PlusDiscRotateEntries
public import SymPlGH.Paper.Section14PlusDiscFamilyRotEntries
public import SymPlGH.Paper.Section14PlusDiscLetterMapApartRoot

/-!
# The entries of the rotations and the closings are apart (Section 14.10, Lemma 14.47)

The entries of a rotation and of a closing cover letters of the leaves of their own parts of the expansion, the parts
standing at disjoint intervals of leaves: the cups, the identities of the dual ports, the expansion of the node, the
identities of the ports, the caps and the last identities of a rotation; the expansion of the node, the identities, the
cap and the identities of a closing. Inside one part the entries of one letter are apart (`idxEntries_apart`), and the
windows of the identities of the dual ports are disjoint. This is the hypothesis `ExtApart` at these nodes
(`Record.rotateLetterEs_apart`, `Record.closeLetterEs_apart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-! ## Entries apart in a set of leaves -/

variable (extCov) in
/-- **A list of entries apart, covering letters of a set of leaves.** -/
def InvP (L : List LetterEntry) (S : ℕ → Prop) : Prop :=
  L.Pairwise (CoverApart extCov) ∧ ∀ e ∈ L, ∀ x, entryCovers extCov e x → S x.1

theorem InvP.ofL {L : List LetterEntry} {lo len : ℕ} (h : InvL extCov L lo len) :
    InvP extCov L fun n => lo ≤ n ∧ n < lo + len := h

theorem InvP.toL {L : List LetterEntry} {S : ℕ → Prop} (h : InvP extCov L S) {lo len : ℕ}
    (hS : ∀ n, S n → lo ≤ n ∧ n < lo + len) : InvL extCov L lo len :=
  ⟨h.1, fun e he x hx => hS _ (h.2 e he x hx)⟩

/-- **Two lists apart covering disjoint sets of leaves are apart together.** -/
theorem InvP.append {L₁ L₂ : List LetterEntry} {S₁ S₂ : ℕ → Prop} (h₁ : InvP extCov L₁ S₁) (h₂ : InvP extCov L₂ S₂)
    (hd : ∀ n, S₁ n → S₂ n → False) : InvP extCov (L₁ ++ L₂) fun n => S₁ n ∨ S₂ n := by
  refine ⟨List.pairwise_append.mpr ⟨h₁.1, h₂.1, fun a ha b hb x hx => ?_⟩, fun e he x hx => ?_⟩
  · exact hd _ (h₁.2 a ha x hx.1) (h₂.2 b hb x hx.2)
  · rcases List.mem_append.mp he with he | he
    · exact Or.inl (h₁.2 e he x hx)
    · exact Or.inr (h₂.2 e he x hx)

theorem InvP.single {e : LetterEntry} {S : ℕ → Prop} (he : ∀ x, entryCovers extCov e x → S x.1) :
    InvP extCov [e] S :=
  ⟨List.pairwise_singleton _ _, fun e' he' x hx => by rw [List.mem_singleton.mp he'] at hx; exact he x hx⟩

theorem InvP.prefL {L : List LetterEntry} {S : ℕ → Prop} (h : InvP extCov L S) (pre : List Step) :
    InvP extCov (prefL pre L) S := by
  refine ⟨List.pairwise_map.mpr (h.1.imp fun {a b} hab x hx => hab x hx), fun e he x hx => ?_⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact h.2 e' he' x hx

/-! ## The windows of the identities of the dual ports -/

theorem sum_take_add_getD_le_nat : ∀ (l : List ℕ) {t t' : ℕ}, t < t' → (l.take t).sum + l.getD t 0 ≤ (l.take t').sum
  | [], t, t', _ => by simp
  | n :: ns, 0, t' + 1, _ => by simp
  | n :: ns, t + 1, t' + 1, h => by
      have := sum_take_add_getD_le_nat ns (t := t) (t' := t') (by omega)
      simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ]
      omega
  | _ :: _, _, 0, h => by omega

/-- **The windows of the letters of the wraps are apart**, at the leaves of the identities. -/
theorem windows_apart (paths : ℕ → List Step) (oQ : ℕ) (ls lw : List ℕ) (m : ℕ) :
    InvP extCov ((List.range m).map fun t => partL (paths t) oQ
      (.idents ls (lw.take t).sum (some ((lw.take t).sum + lw.getD t 0))))
      fun n => oQ ≤ n ∧ n < oQ + ls.length := by
  refine ⟨List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {t t'} htt x hx => ?_), fun e he x hx => ?_⟩
  · obtain ⟨⟨-, g, hg, hw⟩, ⟨-, g', hg', hw'⟩⟩ := hx
    simp only [partL] at hg hg' hw hw'
    rw [hg] at hg'
    cases hg'
    simp only [winOK, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at hw hw'
    have := sum_take_add_getD_le_nat lw htt
    omega
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp he
    exact covers_idents hx

/-! ## Rotations -/

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The entries of a rotation are apart** in the leaves of its expansion
`cup_{Y^∨} ; (1_{Y^∨} ⊗ x ⊗ 1_Y) ; (cap_Y ⊗ 1_{c₂ Y})`, where those of the disc of the node are apart in the leaves of
`x`. -/
theorem rotateEntries_apart (hcov : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    (c₁ c₂ : List Item) (x : CExpr P.R.signature) (pre : List Step) (E : List LetterEntry)
    (o oQ oX oP oD oR' : ℕ)
    (hQ : oQ = o + leafCount (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁))))
    (hX : oX = oQ + leafCount (Cat.idPorts ws (dualPorts (Cat.ports ws c₁))))
    (hP : oP = oX + leafCount x) (hD : oD = oP + leafCount (Cat.idPorts ws (Cat.ports ws c₁)))
    (hR : oR' = oD + leafCount (Cat.capPorts ws (Cat.ports ws c₁)))
    (hE : InvL extCov E oX (leafCount x)) :
    InvL extCov (rotateEntries Cat ws c₁ c₂ o oQ oP oD oR' ++ prefL pre E) o
      (oR' + leafCount (Cat.idPorts ws (Cat.ports ws c₂ ++ Cat.ports ws c₁)) - o) := by
  have hlQ := length_le_leafCount_idPorts Cat ws (dualPorts (Cat.ports ws c₁))
  have hlR := length_le_leafCount_idPorts Cat ws (Cat.ports ws c₂ ++ Cat.ports ws c₁)
  have h1 := InvP.ofL (idxEntries_apart hcov o (leafCount (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁))))
    ((cupGroupLens (Cat.plusProgram ws) (dualPorts (Cat.ports ws c₁))).sum + 1)
    (fun x => (cupGroupIndex (cupGroupLens (Cat.plusProgram ws) (dualPorts (Cat.ports ws c₁))) o x).filter
      (· < (rotateLens Cat ws c₁).sum)) (rotateCupKey (rotateLens Cat ws c₁)))
  have h2 := windows_apart (extCov := extCov) (fun t => rotatePath t ++ [Step.compR, Step.compR, Step.tens_l]) oQ
    (portLens (Cat.plusProgram ws) (dualPorts (Cat.ports ws c₁))) (rotateLens Cat ws c₁) c₁.length
  have h3 := InvP.ofL (idxEntries_apart hcov oP (leafCount (Cat.idPorts ws (Cat.ports ws c₁)))
    ((portLens (Cat.plusProgram ws) (Cat.ports ws c₁)).sum + 1)
    (fun x => (identsLetter (portLens (Cat.plusProgram ws) (Cat.ports ws c₁)) (x.1 - oP) x.2).filter
      (· < (rotateLens Cat ws c₁).sum))
    (fun i => rotateCupKey (rotateLens Cat ws c₁) ((rotateLens Cat ws c₁).sum - 1 - i)))
  have h4 := InvP.ofL (idxEntries_apart hcov oD (leafCount (Cat.capPorts ws (Cat.ports ws c₁)))
    ((portLens (Cat.plusProgram ws) (Cat.ports ws c₁)).sum + 1)
    (capGroupIndex (portLens (Cat.plusProgram ws) (Cat.ports ws c₁)) oD)
    (rotCapKey Cat ws (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁)))))
  have h5 : InvP extCov [partL [] oR' (.front (portLens (Cat.plusProgram ws) (Cat.ports ws c₂ ++ Cat.ports ws c₁))
      0 0 none)] fun n => oR' ≤ n ∧ n < oR' + (Cat.ports ws c₂ ++ Cat.ports ws c₁).length :=
    InvP.single fun x hx => by simpa [portLens] using covers_front hx
  have h6 := (InvP.ofL hE).prefL pre
  have hl2 : (portLens (Cat.plusProgram ws) (dualPorts (Cat.ports ws c₁))).length =
      (dualPorts (Cat.ports ws c₁)).length := by simp [portLens]
  have H := h1.append (h2.append (h3.append (h4.append (h5.append h6 ?_) ?_) ?_) ?_) ?_
  · refine (by simpa only [rotateEntries, List.append_assoc] using H : InvP extCov _ _).toL fun n hn => ?_
    rcases hn with hn | hn | hn | hn | hn | hn <;> omega
  all_goals intro n; omega

/-! ## Closings -/

/-- **The entries of a closing are apart** in the leaves of its expansion `x ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})`, where those
of the disc of the node are apart in the leaves of `x`. -/
theorem closePortEntries_apart (hcov : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    (c₁ d₂ : List Item) (p : ℕ) (x : CExpr P.R.signature) (E : List LetterEntry) (o oL oC oR' : ℕ)
    (hL : oL = o + leafCount x) (hC : oC = oL + leafCount (Cat.idPorts ws (Cat.ports ws c₁))) (hR : oR' = oC + 1)
    (hE : InvL extCov E o (leafCount x)) :
    InvL extCov (prefL [Step.compL] E ++ closePortEntries Cat ws c₁ d₂ p oL oC oR') o
      (oR' + leafCount (Cat.idPorts ws (Cat.ports ws d₂)) - o) := by
  have hlL := length_le_leafCount_idPorts Cat ws (Cat.ports ws c₁)
  have hlR := length_le_leafCount_idPorts Cat ws (Cat.ports ws d₂)
  have h1 := (InvP.ofL hE).prefL [Step.compL]
  have h2 : InvP extCov [partL [] oL (.front (portLens (Cat.plusProgram ws) (Cat.ports ws c₁)) 0 0 none)]
      fun n => oL ≤ n ∧ n < oL + (Cat.ports ws c₁).length :=
    InvP.single fun x hx => by simpa [portLens] using covers_front hx
  have h3 := InvP.ofL (idxEntries_apart hcov oC 1 (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, true)).length
    (fun x => if x.1 = oC then some x.2 else none) (fun q => ([Step.compR, Step.tens_r, Step.tens_l], 0, q)))
  have h4 : InvP extCov [partL [] oR' (.front (portLens (Cat.plusProgram ws) (Cat.ports ws d₂))
      (discLetters Cat ws c₁).length 0 none)] fun n => oR' ≤ n ∧ n < oR' + (Cat.ports ws d₂).length :=
    InvP.single fun x hx => by simpa [portLens] using covers_front hx
  have H := h1.append (h2.append (h3.append h4 ?_) ?_) ?_
  · refine (by simpa only [closePortEntries, closeCapEntries, List.cons_append, List.singleton_append, List.nil_append,
      List.append_assoc] using H : InvP extCov _ _).toL fun n hn => ?_
    rcases hn with hn | hn | hn | hn <;> omega
  all_goals intro n; omega

/-! ## The nodes -/

variable (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The entries of a rotation are apart in the leaves of its expansion** (`ExtApart` at a rotation). -/
theorem Record.rotateLetterEs_apart (hcov : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    {i a k : ℕ} (o : ℕ) (hi : i < r.exprs.length) (he : r.exprs[i] = .rotate a k)
    (hs : (r.plusAt Cat (rleg) K i).isSome)
    (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
    (hsub : ∀ a' p, WrapChild r.exprs[i] a' p →
      Inv3 extCov (sub a' p) (Record.childOff Cat K r i p o) (leafCount (Record.xAt Cat K r a'))) :
    InvL extCov (Record.rotateLetterEs Cat K r i o sub).1 o (leafCount (Record.xAt Cat K r i)) ∧
      InvL extCov (Record.rotateLetterEs Cat K r i o sub).2 o (leafCount (Record.xAt Cat K r i)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  have hxc := xAt_of_plusAt Cat K r hc
  have hpe := plusAt_eq Cat (rleg) K r i hi
  rw [hc, he] at hpe
  replace hpe := hpe
  simp only [PlusCatalogue.nodePlus] at hpe
  rcases hxo : (if a < i then r.plusAt Cat (rleg) K a else none) with _ | x
  · simp [hxo] at hpe
  simp only [hxo] at hpe
  rcases hla : r.exprLegs K a with _ | la
  · simp [hla] at hpe
  rcases hc' : splitItems r.program k la.2 with _ | c'
  · simp [hla, hc'] at hpe
  simp only [hla, hc', Option.bind_some, Option.map_some, Option.some.injEq] at hpe
  have hcx := hpe
  have ha : a < i := by by_contra h; rw [if_neg h] at hxo; cases hxo
  rw [if_pos ha] at hxo
  have hx := hxo
  have hxa := xAt_of_plusAt Cat K r hx
  have IA := (hsub a _ (he ▸ WrapChild.rotate)).1
  rw [hxa] at IA
  have hsplit : ((r.exprLegs K a).bind fun la => splitItems r.program k la.2) = some c' := by
    simp [hla, hc']
  have hcE := hxc.trans hcx
  have hoff : ∀ q, Record.childOff Cat K r i q o = compressedBase (Record.xAt Cat K r i) q o := fun q => rfl
  unfold Record.rotateLetterEs
  rw [List.getElem?_eq_getElem hi, he]
  dsimp only
  rw [hsplit]
  dsimp only
  simp only [hoff, hcE, compressedBase] at IA ⊢
  refine ⟨?_, InvL.prefL ?_ _⟩
  all_goals
    refine (rotateEntries_apart Cat r.program hcov c'.1 c'.2 x _ _ o _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ IA).mono le_rfl ?_ <;>
      simp only [leafCount] <;> omega

/-- **The entries of a closing are apart in the leaves of its expansion** (`ExtApart` at a closing). -/
theorem Record.closeLetterEs_apart (hcov : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    {i a n p : ℕ} (o : ℕ) (hi : i < r.exprs.length) (he : r.exprs[i] = .close a n p)
    (hs : (r.plusAt Cat (rleg) K i).isSome)
    (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry)
    (hsub : ∀ a' q, WrapChild r.exprs[i] a' q →
      Inv3 extCov (sub a' q) (Record.childOff Cat K r i q o) (leafCount (Record.xAt Cat K r a'))) :
    InvL extCov (Record.closeLetterEs Cat K r i o sub).1 o (leafCount (Record.xAt Cat K r i)) ∧
      InvL extCov (Record.closeLetterEs Cat K r i o sub).2 o (leafCount (Record.xAt Cat K r i)) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  have hxc := xAt_of_plusAt Cat K r hc
  have hpe := plusAt_eq Cat (rleg) K r i hi
  rw [hc, he] at hpe
  replace hpe := hpe
  simp only [PlusCatalogue.nodePlus] at hpe
  rcases hxo : (if a < i then r.plusAt Cat (rleg) K a else none) with _ | x
  · simp [hxo] at hpe
  simp only [hxo] at hpe
  rcases hla : r.exprLegs K a with _ | la
  · simp [hla] at hpe
  rcases hc' : splitItems r.program n la.2 with _ | c'
  · simp [hla, hc'] at hpe
  rcases hd' : splitItems r.program (2 * (r.program.word p).length) c'.2 with _ | d'
  · simp [hla, hc', hd'] at hpe
  simp only [hla, hc', hd', Option.bind_some, Option.map_some, Option.some.injEq] at hpe
  have hcx := hpe
  have ha : a < i := by by_contra h; rw [if_neg h] at hxo; cases hxo
  rw [if_pos ha] at hxo
  have hx := hxo
  have hxa := xAt_of_plusAt Cat K r hx
  have IA := (hsub a _ (he ▸ WrapChild.close)).1
  rw [hxa] at IA
  have hsplit : ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some (c', d') := by
    simp [hla, hc', hd']
  have hcE := hxc.trans hcx
  have hoff : ∀ q, Record.childOff Cat K r i q o = compressedBase (Record.xAt Cat K r i) q o := fun q => rfl
  unfold Record.closeLetterEs
  rw [List.getElem?_eq_getElem hi, he]
  dsimp only
  rw [hsplit]
  dsimp only
  simp only [hoff, hcE, compressedBase] at IA ⊢
  refine ⟨?_, InvL.prefL ?_ _⟩
  all_goals
    refine (closePortEntries_apart Cat r.program hcov c'.1 d'.2 p x _ o _ _ _ ?_ ?_ ?_ IA).mono le_rfl ?_ <;>
      simp only [leafCount] <;> omega

end SymPlGH.Paper.Section14Composite
