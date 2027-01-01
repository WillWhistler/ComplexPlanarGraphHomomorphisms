module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabels
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes

/-!
# The labels of the expansions of the nodes of a content

The joins of the expansion of a box, a rotation, a juxtaposition and a closing keep the labels of the letters, and
the labels of their target letters are those of the ports of their items, given the same for the expansions they are
built from (`labels_box`, `labels_rot`, `labels_close`). The labels of the ports are symmetric under duals
(`DualSymm`: the letter `j` of the dual port is the letter `L - 1 - j` of the port).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
variable {W : Type} {lf : ℕ → Option (CExpr P.R.signature)} {portLab : ℕ × Bool → ℕ → W} {mk : ℕ → W} {none₀ : W}

/-- **The labels of the ports are symmetric under duals.** -/
def DualSymm (wsP : WordProgram) (portLab : ℕ × Bool → ℕ → W) : Prop :=
  ∀ P b j, j < (portWordAt wsP (P, b)).length →
    portLab (P, !b) j = portLab (P, b) ((portWordAt wsP (P, b)).length - 1 - j)

variable {Cat ws}

theorem zip_of_map_eq {wsP : WordProgram} {f g : CExpr P.R.signature} {o : ℕ}
    (h : (tgtL wsP f o).map (leafLab lf portLab mk none₀) = (srcLs wsP g (o + leafCount f)).map (leafLab lf portLab mk none₀)) :
    ∀ k, k < (tgtL wsP f o).length → k < (srcLs wsP g (o + leafCount f)).length →
      leafLab lf portLab mk none₀ ((tgtL wsP f o).getD k (0, 0)) =
        leafLab lf portLab mk none₀ ((srcLs wsP g (o + leafCount f)).getD k (0, 0)) := by
  intro k h1 h2
  have := congrArg (fun l => l[k]?) h
  simp only [List.getElem?_map] at this
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem portLetters_empty : portLetters portLab (Cat.plusProgram ws) [(Cat.emptyAddr ws, false)] = [] := by
  simp [portLetters, portWordAt, Cat.word_emptyAddr ws]

theorem labels_idPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ), AgreeLf lf (Cat.idPorts ws ps) o →
    JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) (Cat.idPorts ws ps) o ∧
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o).map (leafLab lf portLab mk none₀) =
      portLetters portLab (Cat.plusProgram ws) ps ∧
    (srcLs (Cat.plusProgram ws) (Cat.idPorts ws ps) o).map (leafLab lf portLab mk none₀) =
      portLetters portLab (Cat.plusProgram ws) ps
  | [], o, h => by
    have := labels_identity (portLab := portLab) (mk := mk) (none₀ := none₀) (ws := Cat.plusProgram ws) _ o h
    rw [portLetters_empty] at this
    exact ⟨joinsPres_identity _ _, this.1, this.2⟩
  | [p], o, h => ⟨joinsPres_identity _ _, labels_identity _ o h⟩
  | p :: q :: ps, o, h => by
    have h1 := labels_identity (portLab := portLab) (mk := mk) (none₀ := none₀) (ws := Cat.plusProgram ws) p o h.tleft
    have h2 := labels_idPorts (q :: ps) _ h.tright
    refine ⟨joinsPres_tensor (joinsPres_identity _ _) h2.1, ?_, ?_⟩
    · simp only [PlusCatalogue.idPorts, tgtL_tensor, List.map_append, h1.1, h2.2.1]
      simp [portLetters]
    · have e : srcLs (Cat.plusProgram ws) (Cat.idPorts ws (p :: q :: ps)) o =
          srcLs (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) p) o ++
            srcLs (Cat.plusProgram ws) (Cat.idPorts ws (q :: ps)) (o + 1) := by
        simp [PlusCatalogue.idPorts, srcLs, runSrc, leafCount]
      have h22 := h2.2.2
      rw [show o + leafCount (CExpr.identity (S := P.R.signature) p) = o + 1 from rfl] at h22
      rw [e, List.map_append, h1.2, h22]
      simp [portLetters]

theorem joinsPres_table {wsP : WordProgram} (l : ℕ) (s t : ℕ × Bool) (o : ℕ)
    (h : AgreeLf lf (CExpr.table (S := P.R.signature) l s t) o) :
    JoinsPres lf portLab mk none₀ wsP (.table l s t) o := by
  have hc := h.leaf (c := CExpr.table l s t) rfl
  rintro x y ⟨φ, j, -, rfl, rfl, -⟩
  rw [leafLab_table hc, leafLab_table hc]

section Box

variable (i : ℕ)

theorem leavesFrom_markersOn : ∀ (off ob : ℕ) (v : Word) (j : ℕ), j < v.length →
    (ob + j, Cat.legTag ws i 0 (off + j) (v.getD j (0, false))) ∈ leavesFrom (markersOn Cat ws i off v) ob
  | off, ob, a :: v, 0, _ => by
    rw [markersOn_cons]; left
  | off, ob, a :: v, j + 1, hj => by
    rw [markersOn_cons]
    simp only [leavesFrom, List.mem_append]
    right
    have := leavesFrom_markersOn (off + 1) (ob + 1) v j (by simp at hj; omega)
    rw [show leafCount (Cat.legTag ws i 0 off a) = 1 from rfl]
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem joinsPres_markersOn : ∀ (off ob : ℕ) (v : Word), AgreeLf lf (markersOn Cat ws i off v) ob →
    JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) (markersOn Cat ws i off v) ob
  | off, ob, [], _ => joinsPres_identity _ _
  | off, ob, a :: v, h => by
    rw [markersOn_cons] at h ⊢
    exact joinsPres_tensor (joinsPres_table _ _ _ _ h.tleft) (joinsPres_markersOn (off + 1) _ v h.tright)

/-- **The labels of a box**: its joins keep the labels, and its target letter `j` has the label of the code of the
leg `j`. -/
theorem labels_box (hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = []) (v : Word)
    (hv : ∀ a ∈ v, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1)
    (k : Fin P.R.signature.coupons) (hin : P.R.signature.input k = []) (hout : (P.R.signature.output k).length = v.length)
    (o : ℕ) (h : AgreeLf lf (Cat.wrapOcc ws (Cat.legTag ws i 0) k [] v) o) :
    JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k [] v) o ∧
    (tgtL (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k [] v) o).map (leafLab lf portLab mk none₀) =
      (List.range v.length).map fun j => mk (legCode i 0 j) := by
  set R := markersOn Cat ws i 0 v
  have hc : Cat.wrapOcc ws (Cat.legTag ws i 0) k [] v =
      .comp (.identity (Cat.emptyAddr ws, false)) (.comp (.occ k) R) := rfl
  rw [hc] at h ⊢
  obtain ⟨-, h2, h3, -, -⟩ := markersOn_facts i hE v hv 0 (o + 2)
  have hR : AgreeLf lf R (o + 2) := h.right.right
  have hmark : ∀ j < v.length, lf (o + 2 + j) = some (Cat.legTag ws i 0 j (v.getD j (0, false))) := by
    intro j hj
    have := hR _ (leavesFrom_markersOn i 0 (o + 2) v j hj)
    simpa using this
  have hocc : lf (o + 1) = some (.occ k) := h.right.left (o + 1, .occ k) (by simp [leavesFrom, leafCount])
  refine ⟨joinsPres_comp (joinsPres_identity _ _) (joinsPres_comp (joinsPres_occ _ _) (joinsPres_markersOn i 0 _ v hR)
    ?_) ?_, ?_⟩
  · intro j h1 h2'
    have hj : j < v.length := by
      simp only [tgtL, runTgt, hin, List.length_map, List.length_range] at h1; omega
    have e1 : (tgtL (Cat.plusProgram ws) (CExpr.occ (S := P.R.signature) k)
        (o + leafCount (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false)))).getD j (0, 0) = (o + 1, 0 + j) := by
      simp [tgtL, runTgt, hin, leafCount, List.getD_eq_getElem?_getD,
        List.getElem?_range (show j < (P.R.signature.output k).length by omega)]
    have e2 : (srcLs (Cat.plusProgram ws) R (o + leafCount (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false))
        + leafCount (CExpr.occ (S := P.R.signature) k))).getD j (0, 0) = (o + 2 + j, 0) := by
      rw [show o + leafCount (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false)) +
        leafCount (CExpr.occ (S := P.R.signature) k) = o + 2 from rfl, h2,
        List.getD_eq_getElem _ _ (by simpa using hj)]; simp
    rw [e1, e2]
    simp only [leafLab, hocc, hin, List.length_nil, Nat.sub_zero, Nat.zero_add]
    rw [show o + 1 + 1 + j = o + 2 + j by omega, hmark j hj]
    simp [PlusCatalogue.legTag, markersOn]
  · intro j h1 _
    simp [tgtL, runTgt, lettersAt, hE] at h1
  · rw [tgtL_comp, tgtL_comp, show o + leafCount (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false)) +
      leafCount (CExpr.occ (S := P.R.signature) k) = o + 2 from rfl, h3]
    simp only [List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply]
    have hj' := List.mem_range.mp hj
    rw [leafLab_table (hmark j hj')]

end Box

section Rot

theorem length_portWordAt_not {wsP : WordProgram} (P : ℕ) (b : Bool) :
    (portWordAt wsP (P, !b)).length = (portWordAt wsP (P, b)).length := by
  cases b <;> simp [portWordAt, WordNode.dualWord]

theorem dual_range {wsP : WordProgram} (hs : DualSymm wsP portLab) (P : ℕ) (b : Bool) :
    (List.range (portWordAt wsP (P, !b)).length).map (portLab (P, !b)) =
      ((List.range (portWordAt wsP (P, b)).length).map (portLab (P, b))).reverse := by
  rw [length_portWordAt_not]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map, List.length_range]
  exact hs P b j h1

theorem portLetters_single (wsP : WordProgram) (w : ℕ × Bool) :
    portLetters portLab wsP [w] = (List.range (portWordAt wsP w).length).map (portLab w) := by
  simp [portLetters]

theorem portLetters_append (wsP : WordProgram) (a b : List (ℕ × Bool)) :
    portLetters portLab wsP (a ++ b) = portLetters portLab wsP a ++ portLetters portLab wsP b := by
  simp [portLetters]

/-- **The labels of a rotation** by the first port of a state. -/
theorem labels_rot (hs : DualSymm (Cat.plusProgram ws) portLab) {x : CExpr P.R.signature} {p : ℕ} {b : Bool}
    {rest : List Item} {o : ℕ} (h : AgreeLf lf (rotExpr (Cat := Cat) (ws := ws) x p b rest) o)
    (hxs : runSrc (Cat.plusProgram ws) x (o + 1 + 1) = [])
    (hx : AgreeLf lf x (o + 1 + 1) → JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) x (o + 1 + 1) ∧
      (tgtL (Cat.plusProgram ws) x (o + 1 + 1)).map (leafLab lf portLab mk none₀) =
        portLetters portLab (Cat.plusProgram ws) ((Cat.flatAddr ws p, b) :: Cat.ports ws rest)) :
    JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) (rotExpr (Cat := Cat) (ws := ws) x p b rest) o ∧
    (tgtL (Cat.plusProgram ws) (rotExpr (Cat := Cat) (ws := ws) x p b rest) o).map (leafLab lf portLab mk none₀) =
      portLetters portLab (Cat.plusProgram ws) (Cat.ports ws rest ++ [(Cat.flatAddr ws p, b)]) := by
  set wsP := Cat.plusProgram ws
  set q : ℕ × Bool := (Cat.flatAddr ws p, b)
  set qd : ℕ × Bool := (Cat.flatAddr ws p, !b)
  set Bp := Cat.idPorts ws (Cat.ports ws rest ++ [q])
  set N := CExpr.tensor (CExpr.identity (S := P.R.signature) qd) (CExpr.tensor x (CExpr.identity q))
  set F := CExpr.tensor (CExpr.cap (S := P.R.signature) q) Bp
  have hr : rotExpr (Cat := Cat) (ws := ws) x p b rest = .comp (.cup qd) (.comp N F) := rfl
  rw [hr] at h ⊢
  have hN : AgreeLf lf N (o + 1) := h.right.left
  have hF : AgreeLf lf F (o + 1 + leafCount N) := h.right.right
  have hcup := labels_cup (portLab := portLab) (mk := mk) (none₀ := none₀) (ws := wsP) qd o h.left
  have hid1 := labels_identity (portLab := portLab) (mk := mk) (none₀ := none₀) (ws := wsP) qd (o + 1) hN.tleft
  obtain ⟨hxj, hxl⟩ := hx hN.tright.tleft
  have hid2 := labels_identity (portLab := portLab) (mk := mk) (none₀ := none₀) (ws := wsP) q (o + 1 + 1 + leafCount x)
    hN.tright.tright
  have hcap := labels_cap (portLab := portLab) (mk := mk) (none₀ := none₀) (ws := wsP) q _ hF.tleft
  obtain ⟨hBj, hBt, hBs⟩ := labels_idPorts (portLab := portLab) (mk := mk) (none₀ := none₀) (Cat := Cat) (ws := ws)
    _ (o + 1 + leafCount N + 1) hF.tright
  have hxsrc : srcLs wsP x (o + 1 + 1) = [] := by simp [srcLs, hxs]
  have hql := dual_range (portLab := portLab) hs (Cat.flatAddr ws p) (!b)
  simp only [Bool.not_not] at hql
  have hqd := dual_range (portLab := portLab) hs (Cat.flatAddr ws p) b
  have hq1 : portLetters portLab wsP [q] = (List.range (portWordAt wsP q).length).map (portLab q) :=
    portLetters_single wsP q
  have hqd1 : portLetters portLab wsP [qd] = ((List.range (portWordAt wsP q).length).map (portLab q)).reverse := by
    rw [portLetters_single]; exact hqd
  have hcons : portLetters portLab wsP (q :: Cat.ports ws rest) = portLetters portLab wsP [q] ++
      portLetters portLab wsP (Cat.ports ws rest) := by
    rw [← portLetters_append]; rfl
  refine ⟨joinsPres_comp (joinsPres_cup _ _) (joinsPres_comp
    (joinsPres_tensor (joinsPres_identity _ _) (joinsPres_tensor hxj (joinsPres_identity _ _)))
    (joinsPres_tensor (joinsPres_cap _ _) hBj) ?_) ?_, ?_⟩
  · -- the target of the state and its identities against the cap and the identities
    apply zip_of_map_eq
    rw [show o + leafCount (CExpr.cup (S := P.R.signature) qd) = o + 1 from rfl]
    have e1 : tgtL wsP N (o + 1) = tgtL wsP (CExpr.identity (S := P.R.signature) qd) (o + 1) ++
        (tgtL wsP x (o + 1 + 1) ++ tgtL wsP (CExpr.identity (S := P.R.signature) q) (o + 1 + 1 + leafCount x)) := by
      simp only [N, tgtL_tensor]; rfl
    have e2 : srcLs wsP F (o + 1 + leafCount N) = srcLs wsP (CExpr.cap (S := P.R.signature) q) (o + 1 + leafCount N) ++
        srcLs wsP Bp (o + 1 + leafCount N + 1) := by
      simp only [F, srcLs, runSrc, List.map_append]; rfl
    rw [e1, e2, List.map_append, List.map_append, List.map_append, hid1.1, hxl, hid2.1, hcap, hBs]
    rw [hqd1, hcons, hq1, portLetters_append, hq1]
    simp [wsP]
  · -- the cup against the identities around the state
    apply zip_of_map_eq
    have e3 : srcLs wsP (CExpr.comp N F) (o + leafCount (CExpr.cup (S := P.R.signature) qd)) =
        srcLs wsP (CExpr.identity (S := P.R.signature) qd) (o + 1) ++
          (srcLs wsP x (o + 1 + 1) ++ srcLs wsP (CExpr.identity (S := P.R.signature) q) (o + 1 + 1 + leafCount x)) := by
      simp only [N, srcLs, runSrc, List.map_append]; rfl
    rw [e3, List.map_append, List.map_append, hid1.2, hxsrc, hid2.2, hcup, portLetters_single, portLetters_single,
      hqd]
    simp [q]
  · rw [tgtL_comp, tgtL_comp]
    have e4 : tgtL wsP F (o + leafCount (CExpr.cup (S := P.R.signature) qd) + leafCount N) =
        tgtL wsP Bp (o + 1 + leafCount N + 1) := by
      simp only [F, tgtL_tensor]; simp [tgtL, runTgt, leafCount]
    rw [e4, hBt]

end Rot

section Close

theorem ports_append' (a b : List Item) : Cat.ports ws (a ++ b) = Cat.ports ws a ++ Cat.ports ws b := by
  simp [PlusCatalogue.ports]

/-- The labels of the source of the cap of the node `p` against its dual. -/
def capLabels (wsP : WordProgram) (portLab : ℕ × Bool → ℕ → W) (w : ℕ × Bool) : List W :=
  ((List.range (portWordAt wsP w).length).map (portLab w)).reverse ++ (List.range (portWordAt wsP w).length).map (portLab w)

theorem labels_M {c1 d2 : List Item} {p o : ℕ}
    (h : AgreeLf lf (CExpr.tensor (Cat.idPorts ws (Cat.ports ws c1)) (CExpr.tensor (CExpr.cap (Cat.flatAddr ws p, true))
      (Cat.idPorts ws (Cat.ports ws d2)))) o) :
    JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) (CExpr.tensor (Cat.idPorts ws (Cat.ports ws c1))
      (CExpr.tensor (CExpr.cap (Cat.flatAddr ws p, true)) (Cat.idPorts ws (Cat.ports ws d2)))) o ∧
    (srcLs (Cat.plusProgram ws) (CExpr.tensor (Cat.idPorts ws (Cat.ports ws c1))
      (CExpr.tensor (CExpr.cap (Cat.flatAddr ws p, true)) (Cat.idPorts ws (Cat.ports ws d2)))) o).map
        (leafLab lf portLab mk none₀) = portLetters portLab (Cat.plusProgram ws) (Cat.ports ws c1) ++
          (capLabels (Cat.plusProgram ws) portLab (Cat.flatAddr ws p, true) ++
            portLetters portLab (Cat.plusProgram ws) (Cat.ports ws d2)) ∧
    (tgtL (Cat.plusProgram ws) (CExpr.tensor (Cat.idPorts ws (Cat.ports ws c1))
      (CExpr.tensor (CExpr.cap (Cat.flatAddr ws p, true)) (Cat.idPorts ws (Cat.ports ws d2)))) o).map
        (leafLab lf portLab mk none₀) = portLetters portLab (Cat.plusProgram ws) (Cat.ports ws (c1 ++ d2)) := by
  obtain ⟨j1, t1, s1⟩ := labels_idPorts (portLab := portLab) (mk := mk) (none₀ := none₀) _ _ h.tleft
  obtain ⟨j2, t2, s2⟩ := labels_idPorts (portLab := portLab) (mk := mk) (none₀ := none₀) _ _ h.tright.tright
  have hcap := labels_cap (portLab := portLab) (mk := mk) (none₀ := none₀) (ws := Cat.plusProgram ws) _ _ h.tright.tleft
  refine ⟨joinsPres_tensor j1 (joinsPres_tensor (joinsPres_cap _ _) j2), ?_, ?_⟩
  · simp only [srcLs, runSrc, List.map_append] at s1 s2 hcap ⊢
    rw [s1, hcap, s2]; rfl
  · rw [tgtL_tensor, tgtL_tensor, List.map_append, List.map_append, t1, t2, ports_append', portLetters_append]
    simp [tgtL, runTgt]

/-- **The labels of a closing**: the closed items read the labels of the cap. -/
theorem labels_close {x : CExpr P.R.signature} {p : ℕ} {c1 d1 d2 : List Item} {o : ℕ}
    (h : AgreeLf lf (closeExpr (Cat := Cat) (ws := ws) x p c1 d2) o)
    (hx : AgreeLf lf x o → JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) x o ∧
      (tgtL (Cat.plusProgram ws) x o).map (leafLab lf portLab mk none₀) =
        portLetters portLab (Cat.plusProgram ws) (Cat.ports ws (c1 ++ d1 ++ d2)))
    (hd1 : portLetters portLab (Cat.plusProgram ws) (Cat.ports ws d1) =
      capLabels (Cat.plusProgram ws) portLab (Cat.flatAddr ws p, true)) :
    JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) (closeExpr (Cat := Cat) (ws := ws) x p c1 d2) o ∧
    (tgtL (Cat.plusProgram ws) (closeExpr (Cat := Cat) (ws := ws) x p c1 d2) o).map (leafLab lf portLab mk none₀) =
      portLetters portLab (Cat.plusProgram ws) (Cat.ports ws (c1 ++ d2)) := by
  obtain ⟨hxj, hxl⟩ := hx h.left
  obtain ⟨hMj, hMs, hMt⟩ := labels_M (Cat := Cat) (ws := ws) (portLab := portLab) (mk := mk) (none₀ := none₀) h.right
  refine ⟨joinsPres_comp hxj hMj (zip_of_map_eq ?_), by rw [closeExpr, tgtL_comp]; exact hMt⟩
  rw [hxl, hMs, ports_append', ports_append', portLetters_append, portLetters_append, hd1, List.append_assoc]

/-- **The labels of a closing at the junction of a state and a cup.** -/
theorem labels_closeCup (hs : DualSymm (Cat.plusProgram ws) portLab) {x : CExpr P.R.signature} {p p' : ℕ}
    {l₀ : List Item} {it : Item} {o : ℕ}
    (h : AgreeLf lf (closeExpr (Cat := Cat) (ws := ws) (.tensor x (.cup (Cat.flatAddr ws p', false))) p l₀
      [Item.node p' true]) o)
    (hx : AgreeLf lf x o → JoinsPres lf portLab mk none₀ (Cat.plusProgram ws) x o ∧
      (tgtL (Cat.plusProgram ws) x o).map (leafLab lf portLab mk none₀) =
        portLetters portLab (Cat.plusProgram ws) (Cat.ports ws (l₀ ++ [it])))
    (hd1 : portLetters portLab (Cat.plusProgram ws) (Cat.ports ws [it, Item.node p' false]) =
      capLabels (Cat.plusProgram ws) portLab (Cat.flatAddr ws p, true)) :
    JoinsPres lf portLab mk none₀ (Cat.plusProgram ws)
      (closeExpr (Cat := Cat) (ws := ws) (.tensor x (.cup (Cat.flatAddr ws p', false))) p l₀ [Item.node p' true]) o ∧
    (tgtL (Cat.plusProgram ws) (closeExpr (Cat := Cat) (ws := ws) (.tensor x (.cup (Cat.flatAddr ws p', false))) p l₀
      [Item.node p' true]) o).map (leafLab lf portLab mk none₀) =
      portLetters portLab (Cat.plusProgram ws) (Cat.ports ws (l₀ ++ [Item.node p' true])) := by
  obtain ⟨hxj, hxl⟩ := hx h.left.tleft
  have hcup := labels_cup (portLab := portLab) (mk := mk) (none₀ := none₀) (ws := Cat.plusProgram ws) _ _ h.left.tright
  obtain ⟨hMj, hMs, hMt⟩ := labels_M (Cat := Cat) (ws := ws) (portLab := portLab) (mk := mk) (none₀ := none₀) h.right
  refine ⟨joinsPres_comp (joinsPres_tensor hxj (joinsPres_cup _ _)) hMj (zip_of_map_eq ?_),
    by rw [closeExpr, tgtL_comp]; exact hMt⟩
  have hdr := dual_range (portLab := portLab) hs (Cat.flatAddr ws p') false
  simp only [Bool.not_false] at hdr
  rw [tgtL_tensor, List.map_append, hxl, hcup, hMs, ← hd1]
  simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_append, portLetters_append, portLetters_single, List.append_assoc]
  rw [hdr]

end Close

section Sym

/-- **Port labels from labels of nodes**: the letter `j` of a port read dual is the letter `L - 1 - j` of its node. -/
def symPortLab (wsP : WordProgram) (t : ℕ → ℕ → W) (p : ℕ × Bool) (j : ℕ) : W :=
  t p.1 (if p.2 then (portWordAt wsP (p.1, false)).length - 1 - j else j)

theorem dualSymm_symPortLab (wsP : WordProgram) (t : ℕ → ℕ → W) : DualSymm wsP (symPortLab wsP t) := by
  intro Q b j hj
  cases b
  · simp [symPortLab]
  · have hl : (portWordAt wsP (Q, true)).length = (portWordAt wsP (Q, false)).length := length_portWordAt_not Q false
    rw [hl] at hj
    simp only [symPortLab, Bool.not_true, hl]
    simp only [Bool.false_eq_true, if_false, if_true]
    congr 1; omega

end Sym

end SymPlGH.Paper.Section14Record
