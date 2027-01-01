module

public import SymPlGH.Even.Direct.White.WhitePetalFuseLabels
public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsMoves
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace
public import SymPlGH.Even.Direct.RouteCore.RouteCoreReps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fused owner typed by the labels of its ports

Section 14 and Lemma 14.34 (every owner recipe is typed by the labels of its ports). A node of the
fusion is typed by labels (`ReplayTable.FoldedExtraction.NFLab`) when its ports
lie on the ribbons of the disk, its two factors are of their shores and its map is typed by labels from some labels of
the words of its factors to the labels of the ports of its row. The steps of the fusion keep the typing by labels: the
rotation of a port (`NFLab.rot`), the cap of two adjacent ends of a ribbon (`NFLab.cap`), the juxtaposition of two nodes
(`NFLab.tensor`), the fusion of two nodes along a ribbon (`NFLab.fuseNF`), the cap of a ribbon with adjacent ends at one
node (`NFLab.capLoopNF`), the greedy elimination (`NFLab.eliminate`) and the juxtaposition of the remaining nodes
(`NFLab.closeNF`); the port labels read the dual labels from the other end and have the lengths of the words at the
addresses of the ports (`ReplayTable.FoldedExtraction.PortLabelsFit`). The nodes of the disk start typed by labels
(`NFLab.init`), so the owner the fusion writes is typed by the labels of its ports
(`ReplayTable.FoldedExtraction.fusedOwner_ownerTyped`), at the route's table sources in particular
(`ReplayTable.FoldedExtraction.fusedOwner_ownerTyped_route`): the transport continues the letters it copies, and an old
label, as any label that is neither the transport nor the label of an island core, has no table source
(`ReplayTable.letterSrcAt_transportLabel`, `ReplayTable.letterSrcAt_apart`, `ReplayTable.letterSrcAt_old`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **Port labels fitting the fusion**: read from the other end of a ribbon a port carries the dual labels, and a port
of a ribbon of the disk carries as many labels as the word at its address has letters. -/
structure PortLabelsFit (ws : WordProgram) (pa : ℕ × Bool → ℕ) (P : ℕ × Bool → List LabelSeg) (es : List ℕ) :
    Prop where
  flip : ∀ e b, P (e, !b) = dualLabels (P (e, b))
  len : ∀ q, q.1 ∈ es → (P q).length = (ws.word (pa q)).length

/-- **A node of the fusion typed by labels** (Lemma 14.34): its ports lie on the ribbons `es`, its two factors are of
their shores, and its map is typed by labels from some labels of the words of its factors to the labels `P` of the ports
of its row. -/
def NFLab (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (P : ℕ × Bool → List LabelSeg)
    (es : List ℕ) (x : List (ℕ × Bool) × NFPay K) : Prop :=
  (∀ q ∈ x.1, q.1 ∈ es) ∧ T.FactorOK true x.2.fb ∧ T.FactorOK false x.2.fa ∧
    ∃ S : List LabelSeg, S.length = (X.vacW x.2.fb ++ X.vacW x.2.fa).length ∧
      x.2.map.LabelsTyped ws listOne tsrc S (x.1.flatMap P)

variable {X} {F : FuseAddrs} {ws : WordProgram} {pa : ℕ × Bool → ℕ} {cross : List ℕ} {word : ℕ → Word}
  {es : List ℕ} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {P : ℕ × Bool → List LabelSeg}

/-- The labels of a row of ports of the disk have the length of the words at their addresses. -/
theorem PortLabelsFit.rowLen (hP : PortLabelsFit ws pa P es) {row : List (ℕ × Bool)} (hrow : ∀ q ∈ row, q.1 ∈ es) :
    (row.flatMap P).length = ((row.map pa).flatMap ws.word).length := by
  induction row with
  | nil => rfl
  | cons q row ih =>
    simp only [List.flatMap_cons, List.map_cons, List.length_append]
    rw [hP.len q (hrow q List.mem_cons_self), ih fun r hr => hrow r (List.mem_cons_of_mem _ hr)]

/-- A typing of a node passes to an equal row. -/
theorem NFLab.row_eq {x : List (ℕ × Bool) × NFPay K} (h : X.NFLab ws listOne tsrc P es x)
    {row' : List (ℕ × Bool)} (e : x.1 = row') : X.NFLab ws listOne tsrc P es (row', x.2) := by
  obtain ⟨row, pay⟩ := x
  dsimp only at e
  subst e
  exact h

/-- The labels of a row of ports of the disk have the length of the words of the ports. -/
theorem PortLabelsFit.row_len' (hP : PortLabelsFit ws pa P es) (pf : PortsFit ws cross pa word es)
    {row : List (ℕ × Bool)} (hrow : ∀ q ∈ row, q.1 ∈ es) :
    (row.flatMap P).length = (row.flatMap (portWord word)).length := by
  induction row with
  | nil => rfl
  | cons q row ih =>
    have hq := hrow q List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append]
    rw [hP.len q hq, ih fun r hr => hrow r (List.mem_cons_of_mem _ hr)]
    obtain ⟨e, b⟩ := q
    rw [pf.word e hq b]

/-- **Rotating the first port of a node to the end keeps its typing by labels** (Section 14): the port word is snaked
around the map, and the factors are carried across its dual by the transport, which continues the letters of the
word. -/
theorem NFLab.rot (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hP : PortLabelsFit ws pa P es)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    {p : ℕ × Bool} {rest : List (ℕ × Bool)} {pay : NFPay K}
    (h : X.NFLab ws listOne tsrc P es (p :: rest, pay)) :
    X.NFLab ws listOne tsrc P es (rest ++ [p], X.rotPay F ws pa p rest pay) := by
  obtain ⟨hes, hb, ha, S, hS, hmap⟩ := h
  dsimp only at hes hb ha hS hmap
  have hp : p.1 ∈ es := hes p List.mem_cons_self
  have hrest : ∀ q ∈ rest, q.1 ∈ es := fun q hq => hes q (List.mem_cons_of_mem _ hq)
  have hx := pf.cross p.1 hp (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  have hb' := X.factorOK_crossF hb oldX basedX
  have ha' := X.factorOK_crossF ha oldX basedX
  have flipP : P (p.1, !p.2) = dualLabels (P p) := hP.flip p.1 p.2
  have lenQ := hP.len (p.1, !p.2) hp
  have lenP := hP.len p hp
  have hlen : (ws.word (pa (p.1, !p.2))).length = (ws.word (pa p)).length := by
    rw [← lenQ, ← lenP, flipP, length_dualLabels]
  have hS' : S.length = (X.vacW pay.fb).length + (X.vacW pay.fa).length := by rw [hS, List.length_append]
  let Lb' : List LabelSeg := if ws.word (pa (p.1, !p.2)) = [] then S.take (X.vacW pay.fb).length
    else List.replicate (X.vacW (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb)).length default
  let La' : List LabelSeg := if ws.word (pa (p.1, !p.2)) = [] then S.drop (X.vacW pay.fb).length
    else List.replicate (X.vacW (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)).length default
  have hLb' : Lb'.length = (X.vacW (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb)).length := by
    by_cases hE : ws.word (pa (p.1, !p.2)) = []
    · simp only [Lb', hE, ↓reduceIte, X.crossF_nil, List.length_take]
      omega
    · simp only [Lb', hE, ↓reduceIte, List.length_replicate]
  have hLa' : La'.length = (X.vacW (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)).length := by
    by_cases hE : ws.word (pa (p.1, !p.2)) = []
    · simp only [La', hE, ↓reduceIte, X.crossF_nil, List.length_drop]
      omega
    · simp only [La', hE, ↓reduceIte, List.length_replicate]
  have hT := X.labelsTyped_pairTransE fits hx hb ha htr (LX := P (p.1, !p.2)) (Lb' := Lb') (La' := La')
    (Lb := S.take (X.vacW pay.fb).length) (La := S.drop (X.vacW pay.fb).length) lenQ hLb' hLa'
    (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
    (fun hE => by simp only [Lb', hE, ↓reduceIte]) (fun hE => by simp only [La', hE, ↓reduceIte])
  rw [List.append_assoc (P (p.1, !p.2)), List.take_append_drop, flipP] at hT
  have hR := labelsTyped_rotPastE (e₀ := F.e₀) (us := X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb) ++
    X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)) (rs := rest.map pa) (LU' := Lb' ++ La')
    (LQ := dualLabels (P p)) (LP := P p) (LU := S) (LR := rest.flatMap P) fits.empty
    (by rw [length_dualLabels, lenP, hlen]) lenP hlen
    (by rw [List.flatMap_append, X.vacAddrs_words fits hb', X.vacAddrs_words fits ha', List.length_append,
      List.length_append, hLb', hLa'])
    (hP.rowLen hrest) (hT.cast (List.append_assoc _ _ _).symm rfl) (hmap.cast rfl (by simp))
  refine ⟨fun q hq => ?_, hb', ha', Lb' ++ La', ?_, ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hrest q hq
    · rw [List.mem_singleton.mp hq]; exact hp
  · rw [List.length_append, List.length_append, hLb', hLa']
    rfl
  · refine hR.cast rfl ?_
    rw [dualLabels_dualLabels, List.flatMap_append, List.flatMap_singleton]

/-- **A cap of two adjacent ends of a ribbon keeps the typing by labels**: the genuine cap closes the labels of one end
and their duals at the other. -/
theorem NFLab.cap (fits : T.FuseFits X F ws cross) (hP : PortLabelsFit ws pa P es) {L R : List (ℕ × Bool)}
    {q : ℕ × Bool} {pay : NFPay K} (h : X.NFLab ws listOne tsrc P es (L ++ q :: (q.1, !q.2) :: R, pay)) :
    X.NFLab ws listOne tsrc P es (L ++ R, capNFPay F pa (q.1, !q.2) L R pay) := by
  obtain ⟨hes, hb, ha, S, hS, hmap⟩ := h
  dsimp only at hes hb ha hS hmap
  have hq : q.1 ∈ es := hes q (by simp)
  have hL : ∀ r ∈ L, r.1 ∈ es := fun r hr => hes r (List.mem_append_left _ hr)
  have hR : ∀ r ∈ R, r.1 ∈ es := fun r hr => hes r (by simp [hr])
  have flipQ : P (q.1, !q.2) = dualLabels (P q) := hP.flip q.1 q.2
  refine ⟨fun r hr => ?_, hb, ha, S, hS, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hL r hr
    · exact hR r hr
  · refine labelsTyped_capAtE (LQ := P (q.1, !q.2)) fits.empty (hP.len _ hq) (hP.rowLen hL) (hP.rowLen hR)
      (hmap.cast rfl ?_) |>.cast rfl (by rw [List.flatMap_append])
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rw [flipQ, dualLabels_dualLabels]

/-- **Juxtaposing two nodes keeps the typing by labels**: the two maps side by side, fed by the normalization of their
four factors. -/
theorem NFLab.tensor (fits : T.FuseFits X F ws cross)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hprod : ∀ s', ∀ ωL ∈ T.vacua s', ∀ ωR ∈ T.vacua s',
      listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
        ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none)
    {x y : List (ℕ × Bool) × NFPay K} (hx : X.NFLab ws listOne tsrc P es x) (hy : X.NFLab ws listOne tsrc P es y) :
    X.NFLab ws listOne tsrc P es (x.1 ++ y.1, X.tensorPay F ws x.2 y.2) := by
  obtain ⟨hesx, hbx, hax, Sx, hSx, hmx⟩ := hx
  obtain ⟨hesy, hby, hay, Sy, hSy, hmy⟩ := hy
  have hfs : FactorsOK T [(x.2.fb,true),(x.2.fa,false),(y.2.fb,true),(y.2.fa,false)] := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hbx
    · exact hax
    · exact hby
    · exact hay
  obtain ⟨hb, ha⟩ := X.factorOK_vnormF fits _ hfs
  obtain ⟨S, hS, hn⟩ := X.labelsTyped_vnormE fits htr hprod _ hfs (L := Sx ++ Sy)
    (by simp only [vlistW, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append] at hSx hSy ⊢; omega)
  refine ⟨fun q hq => ?_, hb, ha, S, hS, ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hesx q hq
    · exact hesy q hq
  · exact hn.comp ((hmx.tensor hmy).cast rfl (List.flatMap_append ..).symm)

/-- **Rotating a node keeps its typing by labels.** -/
theorem NFLab.rotK (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hP : PortLabelsFit ws pa P es)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1)) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), X.NFLab ws listOne tsrc P es x →
      X.NFLab ws listOne tsrc P es (X.rotKNF F ws pa k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (_ :: _, _), h => NFLab.rotK fits pf hP htr k _ (h.rot fits pf hP htr)

/-- **The fusion of two nodes along a ribbon keeps the typing by labels** (Section 14): the second node rotated so that
the other end of the ribbon comes last, the first so that its end comes first, the two juxtaposed and the two ends
capped. -/
theorem NFLab.fuseNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hP : PortLabelsFit ws pa P es)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hprod : ∀ s', ∀ ωL ∈ T.vacua s', ∀ ωR ∈ T.vacua s',
      listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
        ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none)
    {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1) (hq : Direct.mate p ∈ y.1)
    (hx : X.NFLab ws listOne tsrc P es x) (hy : X.NFLab ws listOne tsrc P es y) :
    X.NFLab ws listOne tsrc P es (X.fuseNF F ws pa p x y) := by
  have rx' := NFLab.rotK fits pf hP htr (x.1.idxOf p) x hx
  have ry' := NFLab.rotK fits pf hP htr (y.1.idxOf (Direct.mate p) + 1) y hy
  have ex : (X.rotKNF F ws pa (x.1.idxOf p) x).1 = p :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail := by
    rw [rotKNF_fst, rotate_idxOf hp, List.tail_cons]
  have ey : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1 =
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++ [Direct.mate p] := by
    have hlt := List.idxOf_lt_length_of_mem hq
    rw [rotKNF_fst, List.rotate_eq_drop_append_take (by omega), List.take_add_one,
      List.getElem?_eq_getElem hlt, List.getElem_idxOf]
    simp [List.dropLast_append_of_ne_nil]
  have rt := NFLab.tensor fits htr hprod ry' rx'
  have row : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1 ++ (X.rotKNF F ws pa (x.1.idxOf p) x).1 =
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
        ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) ::
          (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail) := by
    conv_lhs => rw [ey, ex]
    simp [Direct.mate]
  have rc := NFLab.cap fits hP (rt.row_eq row)
  have e2 : ((Direct.mate p).1, !(Direct.mate p).2) = p := by simp
  rw [e2] at rc
  exact rc

/-- **The cap of a ribbon with adjacent ends at one node keeps the typing by labels** (Section 14). -/
theorem NFLab.capLoopNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hP : PortLabelsFit ws pa P es)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    {p : ℕ × Bool} {x : List (ℕ × Bool) × NFPay K} {rest : List (ℕ × Bool)}
    (hR : x.1.rotate (x.1.idxOf p) = p :: Direct.mate p :: rest) (hx : X.NFLab ws listOne tsrc P es x) :
    X.NFLab ws listOne tsrc P es (X.capLoopNF F ws pa p x) := by
  have rx' := NFLab.rotK fits pf hP htr (x.1.idxOf p) x hx
  have ex : (X.rotKNF F ws pa (x.1.idxOf p) x).1 = [] ++ p :: (p.1,!p.2) :: rest := by
    rw [rotKNF_fst, hR, List.nil_append]
  have rc := NFLab.cap fits hP (rx'.row_eq ex)
  have e1 : (X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2 = rest := by rw [ex]; rfl
  simp only [FoldedExtraction.capLoopNF, e1]
  exact rc

/-- **One step of the fusion keeps the typing by labels of every node.** -/
theorem NFLab.elimStep (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hP : PortLabelsFit ws pa P es)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hprod : ∀ s', ∀ ωL ∈ T.vacua s', ∀ ωR ∈ T.vacua s',
      listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
        ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none)
    {nodes : List (List (ℕ × Bool) × NFPay K)} (h : ∀ x ∈ nodes, X.NFLab ws listOne tsrc P es x) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, X.NFLab ws listOne tsrc P es x := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact NFLab.fuseNF fits pf hP htr hprod hp hq (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      obtain ⟨perm, hp, adj⟩ := capSplit_spec hc
      obtain ⟨R, hR⟩ := rotate_of_adjacentIn hp adj
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact NFLab.capLoopNF fits pf hP htr hR (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- **The fusion keeps the typing by labels of every node**, for any number of steps. -/
theorem NFLab.eliminate (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hP : PortLabelsFit ws pa P es)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hprod : ∀ s', ∀ ωL ∈ T.vacua s', ∀ ωR ∈ T.vacua s',
      listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
        ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, X.NFLab ws listOne tsrc P es x) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, X.NFLab ws listOne tsrc P es x
  | 0, _, h => h
  | k + 1, _, h => NFLab.eliminate fits pf hP htr hprod k _ (NFLab.elimStep fits pf hP htr hprod h)

/-- **The juxtaposition of the remaining nodes keeps the typing by labels.** -/
theorem NFLab.closeNF (fits : T.FuseFits X F ws cross)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hprod : ∀ s', ∀ ωL ∈ T.vacua s', ∀ ωR ∈ T.vacua s',
      listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
        ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, X.NFLab ws listOne tsrc P es x) →
      X.NFLab ws listOne tsrc P es (X.closeNF F ws nodes)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, T.factorOK_none true, T.factorOK_none false, [], rfl,
      Expr.labelsTyped_identity ws listOne tsrc F.e₀ (by rw [fits.empty]; rfl)⟩
  | x :: xs, h => NFLab.tensor fits htr hprod (h x List.mem_cons_self)
      (NFLab.closeNF fits htr hprod xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The map left in place of an open factor carries the labels of the factor**: a vacuum coupon becomes the identity
of its word, from the labels of the word; another factor keeps its typing from the empty word. -/
theorem labelsTyped_factorSplit {e : SymPlGH.Record.Direct.Expr} {M : List LabelSeg}
    (typed : ∀ l x y, e = .coupon l x y → ws.word x = [] ∧ ws.word y = [(X.vacLetter l,true)])
    (h : e.LabelsTyped ws listOne tsrc [] M) :
    ∃ S : List LabelSeg, S.length = (X.vacW (factorSplit e).1).length ∧
      (factorSplit e).2.LabelsTyped ws listOne tsrc S M := by
  cases e with
  | coupon l x y =>
    obtain ⟨-, hM⟩ := h.coupon_len
    refine ⟨M, ?_, Expr.labelsTyped_identity ws listOne tsrc y hM⟩
    rw [hM, (typed l x y rfl).2]
    rfl
  | identity w => exact ⟨[], rfl, h⟩
  | cup w => exact ⟨[], rfl, h⟩
  | cap w => exact ⟨[], rfl, h⟩
  | comp f g => exact ⟨[], rfl, h⟩
  | tensor f g => exact ⟨[], rfl, h⟩

/-- **A node of the disk starts the fusion typed by labels**: a coupon with no table source on its row word, a vacuum as
the identity of its current, and an owner typed by the labels of its ports, with its vacuum coupons replaced by the
identities of their words. -/
theorem NFLab.init (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hP : PortLabelsFit ws pa P es) {rowAddr : ℕ → ℕ} {v : MacroVertex} {i : ℕ} (hv : X.FuseNode ws word v)
    (hports : ∀ q ∈ v.2, q.1 ∈ es) (hrow : ws.word (rowAddr i) = v.2.flatMap (portWord word))
    (hcoup : ∀ l, v.1 = .inl l → listOne l = true → ∀ n k j, tsrc l n k j = none)
    (hown : ∀ recipe, v.1 = .inr recipe → recipe.LabelsTyped ws listOne tsrc [] (v.2.flatMap P)) :
    X.NFLab ws listOne tsrc P es (v.2, initPay T F pa rowAddr i v) := by
  obtain ⟨kind, ports⟩ := v
  rcases hv with ⟨l, hl, hnt, hnf, -⟩ | ⟨s, ω, r, hvr, hω, wr⟩ | ⟨vb, va, J₀, hr, hb, ha, tb, ta, cb, ca, -⟩
  · simp only at hl
    subst hl
    have e : initPay T F pa rowAddr i (.inl l, ports) = ⟨.coupon l F.e₀ (rowAddr i), none, none, 1⟩ := by
      simp [initPay, hnt, hnf]
    rw [e]
    exact ⟨hports, T.factorOK_none true, T.factorOK_none false, [], rfl,
      Expr.labelsTyped_coupon ws listOne tsrc l F.e₀ (rowAddr i) (by rw [fits.empty]; rfl)
        (by rw [hrow]; exact hP.row_len' pf hports) (hcoup l rfl)⟩
  · simp only [Prod.mk.injEq] at hvr
    obtain ⟨rfl, rfl⟩ := hvr
    have hr : r ∈ es := hports (r, false) List.mem_cons_self
    have lenr : (P (r, false)).length = 1 := by
      rw [hP.len (r, false) hr, pf.word r hr false]
      simp [portWord, wr]
    have idr := (Expr.labelsTyped_identity ws listOne tsrc (pa (r, false)) (hP.len (r, false) hr)).cast rfl
      (show P (r, false) = [(r, false)].flatMap P by simp)
    by_cases ht : ω ∈ T.vacua true
    · have e : initPay T F pa rowAddr i (.inl ω, [(r,false)]) = ⟨.identity (pa (r,false)), some ω, none, 1⟩ := by
        simp [initPay, ht]
      rw [e]
      exact ⟨hports, fun _ h => (Option.some.inj h) ▸ ht, T.factorOK_none false, P (r, false),
        by simp [vacW, lenr], idr⟩
    · have hf : ω ∈ T.vacua false := by
        cases s
        · exact hω
        · exact absurd hω ht
      have e : initPay T F pa rowAddr i (.inl ω, [(r,false)]) = ⟨.identity (pa (r,false)), none, some ω, 1⟩ := by
        simp [initPay, ht, hf]
      rw [e]
      exact ⟨hports, T.factorOK_none true, fun _ h => (Option.some.inj h) ▸ hf, P (r, false),
        by simp [vacW, lenr], idr⟩
  · simp only at hr
    subst hr
    have e : initPay T F pa rowAddr i (.inr (.comp (.tensor vb va) J₀), ports) =
        ⟨.comp (.tensor (factorSplit vb).2 (factorSplit va).2) J₀, (factorSplit vb).1, (factorSplit va).1, 1⟩ :=
      rfl
    rw [e]
    obtain ⟨M, hm, hJ⟩ := (hown _ rfl).comp_inv
    obtain ⟨S₁, S₂, M₁, M₂, hS, hM, h₁, h₂⟩ := hm.tensor_inv
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hS.symm
    obtain ⟨S₁', l₁, k₁⟩ := X.labelsTyped_factorSplit tb h₁
    obtain ⟨S₂', l₂, k₂⟩ := X.labelsTyped_factorSplit ta h₂
    refine ⟨hports, (X.factorSplit_nfeeds hb tb cb).1, (X.factorSplit_nfeeds ha ta ca).1, S₁' ++ S₂', ?_, ?_⟩
    · simp only [List.length_append, l₁, l₂]
    · exact (k₁.tensor k₂).comp (hJ.cast (by rw [hM]) rfl)

/-- **The owner of a node typed by labels is typed by the labels of its row** when the vacua have no table source: its
vacuum coupons feed the labels of the words of the factors to the map. -/
theorem NFLab.ownerRecipe (fits : T.FuseFits X F ws cross)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = true → ∀ n k j, tsrc ω n k j = none)
    {x : List (ℕ × Bool) × NFPay K} (hx : X.NFLab ws listOne tsrc P es x) :
    (X.ownerRecipe F x.2).LabelsTyped ws listOne tsrc [] (x.1.flatMap P) := by
  obtain ⟨-, hb, ha, S, hS, hmap⟩ := hx
  have hS' : S.length = (X.vacW x.2.fb).length + (X.vacW x.2.fa).length := by rw [hS, List.length_append]
  have h := (X.labelsTyped_vexprE fits hb (hvac true) (L := S.take (X.vacW x.2.fb).length)
    (by rw [List.length_take]; omega)).tensor
    (X.labelsTyped_vexprE fits ha (hvac false) (L := S.drop (X.vacW x.2.fb).length) (by rw [List.length_drop]; omega))
  rw [List.take_append_drop] at h
  exact (h.cast (List.append_nil _) rfl).comp hmap

variable (X) in
/-- **The fused owner of a disk is typed by the labels of its ports** (Lemma 14.34): on a state whose
owner recipes are typed by the labels of their ports, the recipe of the owner the fusion writes is typed by the labels
of its ports after the step, when the transport continues the letters it copies, the vacua, the adjoint products and the
coupon nodes of the disk have no table source, the ribbons of the disk carry replayed letters as many as their words,
and the step keeps the labels of their ends. -/
theorem fusedOwner_ownerTyped
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = true → ∀ n k j, tsrc ω n k j = none)
    (hprod : ∀ s, ∀ ωL ∈ T.vacua s, ∀ ωR ∈ T.vacua s,
      listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = true →
        ∀ n k j, tsrc (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) n k j = none)
    {st st' : MacroState} (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (hd : st'.1 = X.fuseWrite st.1 O IO Bd)
    (hP : ∀ e ∈ IO ++ Bd.map Prod.fst, ∀ b, portLabels st' (e, b) = portLabels st (e, b))
    (wf : st.1.WellFormed) {Z : List MacroVertex} (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (hcoup : ∀ v ∈ O, ∀ l, v.1 = .inl l → listOne l = true → ∀ n k j, tsrc l n k j = none)
    (lens : ∀ e ∈ IO ++ Bd.map Prod.fst,
      (replayRecord (startsLabelled st.strands) st.wiring e).length = (macroWord st.1 e).length)
    (hs : OwnerLabels listOne tsrc st) :
    ∀ v ∈ [X.fusedOwner st.1 O IO Bd], ∀ recipe, v.1 = .inr recipe →
      OwnerTyped st'.1.1 listOne tsrc recipe (v.2.flatMap (portLabels st')) := by
  intro v hv recipe hr
  rw [List.mem_singleton] at hv
  subst hv
  obtain rfl : X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2 = recipe := Sum.inr.inj hr
  obtain ⟨fits, pf, rowsOK⟩ := X.fuseWrite_reads st.1 O IO Bd wf hn in_names oldBased
  obtain ⟨kinds', inEs⟩ := X.fuseWrite_nodes st.1 O IO Bd wf hn kinds ports
  -- the labels of the ports of the disk
  have hPF : PortLabelsFit (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) (X.fusePA st.1 O IO Bd) (portLabels st)
      (IO ++ Bd.map Prod.fst) := by
    refine ⟨fun e b => portLabels_flip st e b, fun q hq => ?_⟩
    obtain ⟨e, b⟩ := q
    have hl : (portLabels st (e, b)).length = (replayRecord (startsLabelled st.strands) st.wiring e).length := by
      unfold portLabels
      split <;> simp [dualLabels]
    rw [hl, lens e hq, pf.word e hq b]
    have hw := macroWord_extendWords st.1 wf (X.fuseMoreOf st.1 O IO Bd) e (in_names e hq)
    cases b <;> simp [portWord, length_dualWord, hw]
  -- the nodes of the disk start typed by labels
  have hstart : ∀ x ∈ X.fuseStart st.1 O IO Bd,
      X.NFLab (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc (portLabels st) (IO ++ Bd.map Prod.fst) x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
    have hOi := List.getElem_mem hi
    have hOm : O[i] ∈ st.1.2.2 := hn.symm.subset (List.mem_append_left _ hOi)
    refine NFLab.init fits pf hPF (kinds' _ hOi) (inEs _ hOi) (rowsOK i hi) (hcoup _ hOi) fun recipe hrec => ?_
    obtain ⟨lab, hT, hsrc, htgt⟩ := hs O[i] hOm recipe hrec
    refine ⟨lab, (Expr.labelTypedOcc_congr recipe lab fun w hw => ?_).mp hT, hsrc, htgt⟩
    exact (WordProgram.word_append _ _ (Expr.addresses_lt recipe (wf.recipes _ hOm recipe hrec) w hw)).symm
  -- the elimination, the juxtaposition and the rotation keep the typing by labels
  have helim := NFLab.eliminate fits pf hPF htr hprod IO.length (X.fuseStart st.1 O IO Bd) hstart
  have hclose : X.NFLab (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc (portLabels st) (IO ++ Bd.map Prod.fst)
      (X.fusedClosed st.1 O IO Bd) := NFLab.closeNF fits htr hprod _ helim
  have hnode : X.NFLab (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc (portLabels st) (IO ++ Bd.map Prod.fst)
      (X.fusedNode st.1 O IO Bd) := NFLab.rotK fits pf hPF htr _ _ hclose
  have hrec := NFLab.ownerRecipe fits hvac hnode
  have hprog : st'.1.1 = st.1.1 ++ X.fuseMoreOf st.1 O IO Bd := by rw [hd]; rfl
  have hlab : (X.fusedNode st.1 O IO Bd).1.flatMap (portLabels st') =
      (X.fusedNode st.1 O IO Bd).1.flatMap (portLabels st) :=
    List.flatMap_congr fun q hq => by
      obtain ⟨e, b⟩ := q
      exact hP e (hnode.1 (e, b) hq) b
  show OwnerTyped st'.1.1 listOne tsrc _ ((X.fusedNode st.1 O IO Bd).1.flatMap (portLabels st'))
  rw [hprog, hlab]
  exact hrec

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The transport of the route continues the letters it copies**: its table source reads the output `j ≥ 1` at the
input `j - 1`, the new current at none. -/
theorem letterSrcAt_transportLabel (coreOf : ℕ → Option CoreKind) (n k j : ℕ) :
    letterSrcAt T.transportLabel coreOf T.transportLabel n k j = if j = 0 then none else some (j - 1) := by
  simp [letterSrcAt, tableSrcAt]

/-- **A label that is neither the transport nor the label of an island core has no table source at the route.** -/
theorem letterSrcAt_apart {l : ℕ} (ht : l ≠ T.transportLabel) (hi : ∀ s, l ∉ T.islandLabels s) (n k j : ℕ) :
    letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel) l n k j = none := by
  simp [letterSrcAt, tableSrcAt, ht, routeCoreOf_islandLabel_none hi]

/-- **An old label has no table source at the route**: it is not the transport and no label of an island core. -/
theorem letterSrcAt_old {l : ℕ} (hl : l ∈ T.oldLabels) (n k j : ℕ) :
    letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel) l n k j = none :=
  T.letterSrcAt_apart (fun e => T.transportApart.1 (e ▸ hl))
    (fun _ hs => (T.apart_of_mem_islandLabels hs).1 hl) n k j

variable {T}

end ReplayTable

end SymPlGH.Record.Direct
