module

public import SymPlGH.Paper.Section14RecordPlusValueItems

/-!
# The transport of a current past a list of ports denotes the transport past its string

Over the program of the expansion of a record, the transport of a bank current `M` past one port `a` of a node
(the transport table at the concatenations of the port with the two currents, then the reader of the transported
current) denotes the transport `transV` of the catalogue past the string of the port (`cden_transB`); past a list of
ports, the last port crossed first, it denotes the transport past the string of the list (`cden_transF`), by the
transport along a concatenation (`KitAtTransFold`). The current carried past the ports is the current carried past
their string (`trF_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped BigOperators

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {ws : WordProgram}

/-- **A value followed by the reader of its first output letter and the identity of the rest** is the value. -/
theorem comp_reads_eqOn (d : ℕ → ℕ) (x : NVal) (a : Letter) (Y : Word) (h : x.tgt = a :: Y) :
    NVal.EqOn d (NVal.comp d x (NVal.tensor (NVal.idOn [a]) (NVal.idOn Y))) x := by
  have e := comp_idOn_right (d := d) x
  rw [h] at e
  exact (NVal.EqOn.comp (NVal.EqOn.refl (d := d) x) (tensor_idOn_eqOn (d := d) [a] Y) (by rw [h]; rfl)).trans e

/-- **The current carried past a list of ports is the current carried past its string.** -/
theorem trF_eq (F : KitAtTransFold Cat dimE) : ∀ (L : List (ℕ × Bool)) (M : ℕ),
    Cat.trF ws L M = Cat.trW (Cat.pws ws L) M
  | [], M => (F.trW_nil M).symm
  | a :: L, M => by
      rw [PlusCatalogue.trF, trF_eq F L M, ← F.trW_append, pws_cons]

section Trans

variable (h : PieceHyps Cat ws dimE) (F : KitAtTransFold Cat dimE)
include h F

/-- **The transport of a bank current past one port of a node** denotes the transport past the string of the
port. -/
theorem cden_transB {a : ℕ × Bool} (ha : a.1 < Cat.n1 ws)
    (hold : ∀ x ∈ portWordAt (Cat.plusProgram ws) a, x.1 ∈ Cat.oldNames) {M : ℕ} (hM : Cat.bank M) :
    CDen (Cat.plusProgram ws) (Cat.transB ws a M) (Cat.transV (portWordAt (Cat.plusProgram ws) a) M) := by
  obtain ⟨q, b⟩ := a
  set Y := portWordAt (Cat.plusProgram ws) (q, b) with hY
  have hMl := F.bank_letters M hM
  have hNl := F.bank_letters _ (F.bank_trW Y M hM)
  have lY : Cat.Listed Y := h.port (q, b)
  have e1 : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws q b (M, false) true, false) = Y ++ [(M, false)] := by
    show (Cat.plusProgram ws).word _ = _
    rw [Cat.word_transAddr _ _ ha _ _ hMl, ite_eq_left rfl, word_portNode ha]
  have e2 : portWordAt (Cat.plusProgram ws) (Cat.transAddr ws q b (Cat.trW Y M, false) false, false) =
      (Cat.trW Y M, false) :: Y := by
    show (Cat.plusProgram ws).word _ = _
    rw [Cat.word_transAddr _ _ ha _ _ hNl, if_neg (by simp), word_portNode ha]
  have hs : (P.X.table Cat.transLabel (portWordAt (Cat.plusProgram ws) (Cat.transAddr ws q b (M, false) true, false))
      (portWordAt (Cat.plusProgram ws) (Cat.transAddr ws q b (Cat.trW Y M, false) false, false))).isSome := by
    rw [e1, e2]; exact Cat.trans_some _ M hold hM
  have hT := cden_table (P := P) (pw := Cat.plusProgram ws) Cat.transLabel _ _ hs
  rw [e1, e2] at hT
  have iY : CDen (Cat.plusProgram ws) (.identity (q, b)) (NVal.idOn Y) :=
    cden_identity (P := P) (pw := Cat.plusProgram ws) (q, b)
  have rN := cden_read (P := P) (pw := Cat.plusProgram ws) (Cat.trW Y M, false)
  exact (cden_comp (dimE := dimE) hT (cden_tensor rN iY) (by simp [tableVal, NVal.tensor, NVal.idOn])
    (h.dfits (by simp [tableVal, lY, hNl]))).of_eqOn
    (comp_reads_eqOn dimE _ _ _ (by simp [tableVal]))
    (h.dfits (by simp [NVal.comp, tableVal, lY, hMl]))
    (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, lY, hNl]))

/-- **The transport of a bank current past a list of ports of nodes** denotes the transport past the string of the
list. -/
theorem cden_transF : ∀ (L : List (ℕ × Bool)) (M : ℕ), (∀ a ∈ L, a.1 < Cat.n1 ws) →
    (∀ a ∈ L, ∀ x ∈ portWordAt (Cat.plusProgram ws) a, x.1 ∈ Cat.oldNames) → Cat.bank M →
    CDen (Cat.plusProgram ws) (Cat.transF ws L M) (Cat.transV (Cat.pws ws L) M)
  | [], M, _, _, hM => by
      have hMl := F.bank_letters M hM
      have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.leafAddr ws (M, false), false)
      rw [show portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws (M, false), false) = [(M, false)] by
        simp [portWordAt, Cat.word_leafAddr _ _ hMl]] at this
      exact this.of_eqOn (dimE := dimE) (F.transV_nil M hM).symm (h.dfits (by simp [NVal.idOn, hMl]))
        (h.dfits (by simp [NVal.idOn, hMl]))
  | [a], M, hq, hold, hM => by
      have e : Cat.pws ws [a] = portWordAt (Cat.plusProgram ws) a := by simp [PlusCatalogue.pws]
      rw [e]
      exact cden_transB h F (hq a (by simp)) (hold a (by simp)) hM
  | a :: b :: L, M, hq, hold, hM => by
      show CDen _ (.comp (.tensor (.identity a) (Cat.transF ws (b :: L) M))
        (.tensor (Cat.transB ws a (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L)))) _
      have IH := cden_transF (b :: L) M (fun x hx => hq x (List.mem_cons_of_mem _ hx))
        (fun x hx => hold x (List.mem_cons_of_mem _ hx)) hM
      rw [trF_eq F]
      have hRb := F.bank_trW (Cat.pws ws (b :: L)) M hM
      have B := cden_transB h F (hq a List.mem_cons_self) (hold a List.mem_cons_self) hRb
      have hMl := F.bank_letters M hM
      have hRl := F.bank_letters _ hRb
      have hNl := F.bank_letters _ (F.bank_trW (portWordAt (Cat.plusProgram ws) a) _ hRb)
      have lY := h.port a
      have lZ := h.pws (b :: L)
      have c := cden_comp (dimE := dimE) (cden_tensor (cden_identity (P := P) (pw := Cat.plusProgram ws) a) IH)
        (cden_tensor B (cden_idPorts h (b :: L)))
        (by simp [NVal.tensor, NVal.idOn, PlusCatalogue.transV, tableVal])
        (h.dfits (by simp [NVal.tensor, NVal.idOn, PlusCatalogue.transV, tableVal, lY, lZ, hRl]))
      have hold' : ∀ x ∈ portWordAt (Cat.plusProgram ws) a ++ Cat.pws ws (b :: L), x.1 ∈ Cat.oldNames := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hold a List.mem_cons_self x hx
        · simp only [PlusCatalogue.pws, List.mem_flatMap] at hx
          obtain ⟨p, hp, hxp⟩ := hx
          exact hold p (List.mem_cons_of_mem _ hp) x hxp
      rw [pws_cons]
      exact c.of_eqOn (dimE := dimE) (F.transV_append _ _ M hold' hM).symm
        (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, PlusCatalogue.transV, tableVal, lY, lZ, hMl]))
        (h.dfits (by simp [NVal.comp, NVal.tensor, NVal.idOn, PlusCatalogue.transV, tableVal, lY, lZ, hNl]))


end Trans

/-! ## The sides of a rotation -/

section Sides

variable {K : RecordKit} {wk : ℕ → Word} {m : ℕ} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record}

theorem splitItems_zero (ws : WordProgram) (l : List Item) : splitItems ws 0 l = some ([], l) := by
  cases l <;> simp [splitItems]

/-- Ports of nodes of the program. -/
def NodePorts (Cat : PlusCatalogue P) (ws : WordProgram) (L : List (ℕ × Bool)) : Prop :=
  ∀ a ∈ L, ∃ i b, i < ws.length ∧ a = (Cat.flatAddr ws i, b)

theorem nodePorts_dual {L : List (ℕ × Bool)} (hL : NodePorts Cat ws L) : NodePorts Cat ws (dualPorts L) := by
  intro a ha
  simp only [dualPorts, List.mem_map, List.mem_reverse] at ha
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨i, b, hi, rfl⟩ := hL a' ha'
  exact ⟨i, !b, hi, rfl⟩

theorem nodePorts_ports {l : List Item} (hl : ∀ it ∈ l, it.InProgram ws) (hok : l.all (itemIsNode ws) = true) :
    NodePorts Cat ws (Cat.ports ws l) := by
  intro a ha
  simp only [PlusCatalogue.ports, List.mem_flatMap] at ha
  obtain ⟨it, hit, hai⟩ := ha
  have hn := List.all_eq_true.mp hok it hit
  cases it with
  | node i b =>
      simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hai
      exact ⟨i, b, hl _ hit, hai⟩
  | wire _ => simp [itemIsNode] at hn

theorem NodePorts.lt {L : List (ℕ × Bool)} (hL : NodePorts Cat ws L) : ∀ a ∈ L, a.1 < Cat.n1 ws := by
  intro a ha
  obtain ⟨i, b, hi, rfl⟩ := hL a ha
  exact flatAddr_lt_n1 Cat hi

theorem NodePorts.old (h : PieceHyps Cat ws dimE) {L : List (ℕ × Bool)} (hL : NodePorts Cat ws L) :
    ∀ a ∈ L, ∀ x ∈ portWordAt (Cat.plusProgram ws) a, x.1 ∈ Cat.oldNames := by
  intro a ha x hx
  obtain ⟨i, b, hi, rfl⟩ := hL a ha
  rw [port_flat hi] at hx
  cases b
  · exact h.flatW_old _ x hx
  · simp only [if_true, WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact h.flatW_old _ y hy

/-- **A side of a rotation denotes the value of its node**: at the identity of the string of a node `p` of the
program, or the inverse map `β` of it past a wire, with `k = |p|` the letters of the rotation and `D` the dual ports
of the first items of the target of the map, whose string is that of `p`, the side `sideE` of the expansion denotes a
value that the node reads with its scalar. -/
theorem side_den (H : ValueHyps Cat dimE K wk m leg r) {t k p : ℕ} (ht : t < r.exprs.length)
    (hk : (r.program.word p).length = k)
    (hside : r.exprs[t]? = some (.ident p) ∨ ∃ w, r.exprs[t]? = some (.transport p w true))
    {s : ℂ} (hs : s = 1) {x : CExpr P.R.signature} {N : NVal} (hxN : CDen (Cat.plusProgram r.program) x N)
    (hrN : (nodeValue K r t).ReadsN dimE wk s N)
    {lt : List Item × List Item} (hlt : r.exprLegs K t = some lt) {cS cT : List Item × List Item}
    (hcS : splitItems r.program ((itemsWord r.program lt.1).length - k) lt.1 = some cS)
    (hcT : splitItems r.program k lt.2 = some cT)
    {cJ1 : List Item} (hJ1 : ∀ it ∈ cJ1, it.InProgram r.program)
    (hJw : WordNode.dualWord (itemsWord r.program cJ1) = r.program.word p) :
    ∃ N', CDen (Cat.plusProgram r.program)
        (Cat.sideE r.program (dualPorts (Cat.ports r.program cJ1)) (cJ1.all (itemIsNode r.program)) cS.1 cT.2 x) N' ∧
      (nodeValue K r t).ReadsN dimE wk s N' := by
  by_cases hok : cJ1.all (itemIsNode r.program) = true
  swap
  · rw [Bool.not_eq_true] at hok
    rw [PlusCatalogue.sideE, hok]
    exact ⟨N, hxN, hrN⟩
  rw [PlusCatalogue.sideE, if_pos hok]
  have KD := H.laws.dims
  have hP := H.pieces
  have F := H.laws.fold
  have hV := nodeValue_eq K r t ht
  have hL := exprLegs_eq K r t ht
  rw [hlt] at hL
  set D := dualPorts (Cat.ports r.program cJ1) with hD
  have hDn : NodePorts Cat r.program D := nodePorts_dual (nodePorts_ports hJ1 hok)
  set Y := Cat.flatW (r.program.word p) with hY
  have hpws : Cat.pws r.program D = Y := by
    rw [hD, pws_dualPorts, pws_ports hP KD.wl cJ1 hJ1, ← flatW_dual KD.wl, hJw]
  have hpwsd : Cat.pws r.program (dualPorts D) = WordNode.dualWord Y := by
    rw [pws_dualPorts, hpws]
  have hpw : Cat.portsWord r.program D = Y := hpws
  have lY : Cat.Listed Y := hP.flatW_listed (r.program.word p)
  rcases hside with he | ⟨w, he⟩
  · -- the identity of the string of `p`
    have he' : r.exprs[t] = .ident p := by rw [List.getElem?_eq_getElem ht] at he; exact Option.some.inj he
    rw [he'] at hL hV
    simp only [ENode.legs, Option.some.injEq] at hL
    subst hL
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hk, Nat.sub_self,
      splitItems_zero] at hcS
    cases hcS
    by_cases hk0 : k = 0
    · subst hk0
      rw [splitItems_zero] at hcT
      cases hcT
      exact ⟨N, hxN, hrN⟩
    · have hcT' : cT = ([Item.node p false], []) := by
        simp only [splitItems, hk0, ↓reduceIte, Item.word, hk, le_refl, Nat.sub_self, Option.map_some] at hcT
        exact (Option.some.inj hcT).symm
      subst hcT'
      simp only [PlusCatalogue.sideCore]
      have hid := cden_idItemsDual hP KD.wl cJ1 hJ1
      rw [hJw] at hid
      refine ⟨_, hid, ?_⟩
      rw [hV]
      simp only [ENode.value]
      rw [hs]; exact readsN_idOn (r.program.word p)
  · -- the inverse map `β` of the string of `p` past the wire `w`
    have he' : r.exprs[t] = .transport p w true := by
      rw [List.getElem?_eq_getElem ht] at he; exact Option.some.inj he
    rw [he'] at hL hV
    simp only [ENode.value] at hV
    obtain ⟨hsrc, hrest⟩ := H.laws.transport (r.program.word p) w true
    simp only [↓reduceIte] at hsrc
    simp only [ENode.legs, Option.some.injEq] at hL
    subst hL
    have hS1 : kitItems r.program p false (K.transport (r.program.word p) w true).src =
        [Item.wire (K.wire w), Item.node p false] := by
      rw [hsrc]; simp [kitItems]
    simp only [Bool.not_true] at hcS hcT
    rw [hS1] at hcS
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hk, List.length_cons,
      List.singleton_append, Nat.add_sub_cancel_left, splitItems, one_ne_zero, ↓reduceIte, List.length_singleton,
      le_refl, Nat.sub_self, splitItems_zero, Option.map_some] at hcS
    cases hcS
    have hT1 : kitItems r.program p true (K.transport (r.program.word p) w true).tgt =
        Item.node p false :: ((K.transport (r.program.word p) w true).tgt.drop k).map Item.wire := by
      simp [kitItems, hk]
    rw [hT1] at hcT
    by_cases hk0 : k = 0
    · rw [hk0, splitItems_zero] at hcT
      cases hcT
      simp only [PlusCatalogue.sideCore]
      exact ⟨N, hxN, hrN⟩
    have hcT' : cT = ([Item.node p false], ((K.transport (r.program.word p) w true).tgt.drop k).map Item.wire) := by
      simp only [splitItems, hk0, ↓reduceIte, Item.word, hk, le_refl, Nat.sub_self, splitItems_zero,
        Option.map_some] at hcT
      exact (Option.some.inj hcT).symm
    subst hcT'
    rcases hd : (K.transport (r.program.word p) w true).tgt.drop k with _ | ⟨b, _ | ⟨b', l⟩⟩
    · simp only [List.map_nil, PlusCatalogue.sideCore]
      exact ⟨N, hxN, hrN⟩
    swap
    · simp only [List.map_cons, PlusCatalogue.sideCore]
      exact ⟨N, hxN, hrN⟩
    simp only [List.map_cons, List.map_nil, PlusCatalogue.sideCore]
    rcases hw : Cat.wl (K.wire w) with _ | ⟨⟨M, bb⟩, _ | ⟨y, l⟩⟩
    · simp only
      exact ⟨N, hxN, hrN⟩
    swap
    · simp only
      exact ⟨N, hxN, hrN⟩
    have leafW : ∀ a ∈ Cat.letters, portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, false) = [a] :=
      fun a ha => by simp [portWordAt, Cat.word_leafAddr _ _ ha]
    have iD := cden_idPorts hP D
    rw [hpws] at iD
    cases bb
    swap
    · -- the dual current of a bank: the transport past `D` with its two current legs bent
      simp only [hpw, trF_eq F, hpws]
      split_ifs with hg
      swap
      · exact ⟨N, hxN, hrN⟩
      obtain ⟨hin, hbk, hrt, -⟩ := hg
      obtain ⟨hsrcB, nn, hnn, htgtB, hRB⟩ := H.laws.bent (r.program.word p) w M hin hw hbk hrt
      have hNt : (M, true) ∈ Cat.letters := hP.wl (K.wire w) (M, true) (by rw [hw]; simp)
      have hMt : (Cat.trW (WordNode.dualWord Y) M, true) ∈ Cat.letters := hP.wl nn _ (by rw [hnn]; simp [hY])
      have hNf : (M, false) ∈ Cat.letters := Cat.letters_dual _ hNt
      have hMf : (Cat.trW (WordNode.dualWord Y) M, false) ∈ Cat.letters := Cat.letters_dual _ hMt
      have hTR := cden_transF hP F D (Cat.trW (WordNode.dualWord Y) M) hDn.lt (hDn.old hP) hbk
      rw [hpws] at hTR
      have iNt := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.leafAddr r.program (M, true), false)
      rw [leafW _ hNt] at iNt
      have iMt := cden_identity (P := P) (pw := Cat.plusProgram r.program)
        (Cat.leafAddr r.program (Cat.trW (WordNode.dualWord Y) M, true), false)
      rw [leafW _ hMt] at iMt
      have uM := cden_cup (pw := Cat.plusProgram r.program) hP.turns
        (Cat.leafAddr r.program (Cat.trW (WordNode.dualWord Y) M, false), false)
        (hP.dfits (by rw [leafW _ hMf]; simp [hMf]))
      rw [leafW _ hMf] at uM
      have kN := cden_cap (pw := Cat.plusProgram r.program) hP.turns (Cat.leafAddr r.program (M, false), false)
        (hP.dfits (by rw [leafW _ hNf]; simp [hNf]))
      rw [leafW _ hNf] at kN
      have c23 := cden_comp (dimE := dimE) (cden_tensor iNt (cden_tensor hTR iMt))
        (cden_tensor kN (cden_tensor iD iMt))
        (by simp [NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.transV, tableVal, dualWord_one_letter, hrt])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, PlusCatalogue.transV, tableVal, lY, hNt, hNf, hMt, hrt, ← hY]))
      have cC := cden_comp (dimE := dimE) (cden_tensor iNt (cden_tensor iD uM)) c23
        (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, PlusCatalogue.transV, tableVal, dualWord_one_letter])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, lY, hNt, hMf, hMt, dualWord_one_letter, ← hY]))
      refine ⟨_, cC, ?_, ?_, ?_⟩
      · rw [hV, hsrcB, ← flatW_eq KD.wl]
        simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.flatW, hw, hY]
      · rw [hV, htgtB, ← flatW_eq KD.wl, flatW_append]
        simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.flatW, hnn, hY]
      · rw [hV, hs]
        exact hRB
    · -- an undualled bank current: the transport past the dual ports between the cup and the pairing of `D`
      simp only [trF_eq F, hpwsd]
      split_ifs with hg
      swap
      · exact ⟨N, hxN, hrN⟩
      obtain ⟨hbank, -⟩ := hg
      have hlaw := hrest M hw hbank
      simp only [↓reduceIte] at hlaw
      obtain ⟨nn, hnn, htgt, hR⟩ := hlaw
      have hMl : (M, false) ∈ Cat.letters := hP.wl (K.wire w) (M, false) (by rw [hw]; simp)
      have hNl : (Cat.trW (WordNode.dualWord Y) M, false) ∈ Cat.letters := hP.wl nn _ (by rw [hnn]; simp [hY])
      have uD := cden_cupPorts hP D
      rw [hpws] at uD
      have kD := cden_capPorts hP D
      rw [hpws] at kD
      have hT := cden_transF hP F (dualPorts D) M (nodePorts_dual hDn).lt ((nodePorts_dual hDn).old hP) hbank
      rw [hpwsd] at hT
      have iM := cden_identity (P := P) (pw := Cat.plusProgram r.program) (Cat.leafAddr r.program (M, false), false)
      rw [leafW _ hMl] at iM
      have iN := cden_identity (P := P) (pw := Cat.plusProgram r.program)
        (Cat.leafAddr r.program (Cat.trW (WordNode.dualWord Y) M, false), false)
      rw [leafW _ hNl] at iN
      have c23 := cden_comp (dimE := dimE) (cden_tensor iD (cden_tensor hT iD)) (cden_tensor iD (cden_tensor iN kD))
        (by simp [NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.transV, tableVal])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, PlusCatalogue.transV, tableVal, lY, hNl, ← hY]))
      have cC := cden_comp (dimE := dimE) (cden_tensor uD (cden_tensor iM iD)) c23
        (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, PlusCatalogue.transV, tableVal])
        (hP.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, lY, hMl, ← hY]))
      refine ⟨_, cC, ?_, ?_, ?_⟩
      · rw [hV, hsrc, ← flatW_eq KD.wl]
        simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.flatW, hw, hY]
      · rw [hV, htgt, ← flatW_eq KD.wl, flatW_append]
        simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf, PlusCatalogue.flatW, hnn, hY]
      · rw [hV, hs]
        exact hR

/-- **The strings of a side of a rotation**: the first `k` letters of its target and the last `k` letters of its
source are the string of `p`. -/
theorem rotSide_words (H : ValueHyps Cat dimE K wk m leg r) {t k p : ℕ} (ht : t < r.exprs.length)
    (hk : (r.program.word p).length = k)
    (hside : r.exprs[t]? = some (.ident p) ∨ ∃ w, r.exprs[t]? = some (.transport p w true)) :
    (nodeValue K r t).tgt.take k = r.program.word p ∧
      (nodeValue K r t).src.drop ((nodeValue K r t).src.length - k) = r.program.word p := by
  obtain ⟨src, tgt, hLt, hws, hwt, -⟩ := H.typed t ht
  have hL := exprLegs_eq K r t ht
  rw [hLt] at hL
  rw [← hws, ← hwt]
  rcases hside with he | ⟨w, he⟩
  · have he' : r.exprs[t] = .ident p := by rw [List.getElem?_eq_getElem ht] at he; exact Option.some.inj he
    rw [he'] at hL
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
    obtain ⟨rfl, rfl⟩ := hL
    simp [itemsWord, Item.word, ← hk]
  · have he' : r.exprs[t] = .transport p w true := by
      rw [List.getElem?_eq_getElem ht] at he; exact Option.some.inj he
    rw [he'] at hL
    obtain ⟨hsrc, -⟩ := H.laws.transport (r.program.word p) w true
    simp only [↓reduceIte] at hsrc
    simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq, Bool.not_true] at hL
    obtain ⟨rfl, rfl⟩ := hL
    rw [hsrc]
    constructor
    · simp [kitItems, itemsWord, Item.word, ← hk]
    · simp [kitItems, itemsWord, Item.word, ← hk]

end Sides

end SymPlGH.Paper.Section14Record
