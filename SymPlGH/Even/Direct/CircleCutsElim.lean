module

public import SymPlGH.Even.Direct.CircleCutsCap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The circle cuts through the elimination of a disk

Lemma 14.23 (the fusion of a disk is a planar elimination of its nodes) and
Lemma 14.34 (the strands are paths and circles).

The closed classes of the joins through the disk are the classes of slots of the disk joined through the disk with no
slot of a current node (`elimClosed`). Through the elimination, the circle cuts of the maps of the nodes stay at most
those of the nodes at the start, one for each closed class, and a bounded number per step (`circle_eliminate`): a step
rotates two nodes at most once per port (four circle cuts a rotation), juxtaposes them (twelve) and caps the ribbon,
which closes one circle for each new closed class (`circle_fuse`, `circle_cap`): a circle closed by the cap is a class
of the middle word of the cap joined only through the two nodes and the ribbon, which has no slot of a current node
after the step and had one before, and two such circles are distinct classes (`cutCount_capNFPay_le`,
`length_closedReps_add_le`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Defs

variable {K : Type} (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (rail : Letter → Bool) (word : ℕ → Word)

/-- **The circle cuts of the maps of the nodes of a fusion.** -/
def fuseNodesCut (nodes : List (List (ℕ × Bool) × NFPay K)) : ℕ :=
  (nodes.map fun x => Expr.cutCount ws listOne tsrc rail x.2.map).sum

/-- **The closed classes of the joins through the disk** (Section 14): the first slots of the disk of the classes of
the joins through the disk with no slot of a current node. -/
def elimClosed (nodes₀ : List (List (ℕ × Bool) × NFPay K)) (IO : List ℕ)
    (nodes : List (List (ℕ × Bool) × NFPay K)) (Rs : List ℕ) : List ((ℕ × Bool) × ℕ) :=
  closedReps (fuseRowSlots word (nodes₀.flatMap Prod.fst)) (fuseRowSlots word (nodes.flatMap Prod.fst))
    (Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs))

/-- The cut count of a list headed by a node adds the cut count of its map. -/
theorem fuseNodesCut_cons (x : List (ℕ × Bool) × NFPay K) (xs : List (List (ℕ × Bool) × NFPay K)) :
    fuseNodesCut ws listOne tsrc rail (x :: xs) =
      Expr.cutCount ws listOne tsrc rail x.2.map + fuseNodesCut ws listOne tsrc rail xs := by
  simp [fuseNodesCut]

/-- The cut count of fused nodes is invariant under permutations. -/
theorem fuseNodesCut_perm {xs ys : List (List (ℕ × Bool) × NFPay K)} (h : xs.Perm ys) :
    fuseNodesCut ws listOne tsrc rail xs = fuseNodesCut ws listOne tsrc rail ys :=
  (h.map _).sum_eq

end Defs

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

variable (rail : Letter → Bool)

/-- **A fusion of two nodes closes one circle per new closed class** (Section 14): the circle cuts of the
fused node are at most those of the two nodes, four per rotation, twelve for the juxtaposition and one for each class
the cap closes. -/
theorem circle_fuse {cross : List ℕ} (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) (hF : F.Below ws.length) (hpa : ∀ q, pa q < ws.length)
    {nodes₀ nodes : List (List (ℕ × Bool) × NFPay K)} {IO Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z)
    (hJ : ElimJoins ws listOne tsrc word nodes₀ IO nodes Rs)
    (hsub : ∀ q ∈ nodes.flatMap Prod.fst, q ∈ nodes₀.flatMap Prod.fst) (hnd₀ : (nodes₀.flatMap Prod.fst).Nodup)
    (hw : ∀ x ∈ nodes, x.2.map.Within ws.length) {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K}
    {rest : List (List (ℕ × Bool) × NFPay K)} (hs : fuseSplit nodes = some (p, x, y, rest)) :
    fuseNodesCut ws listOne tsrc rail (X.fuseNF F ws pa p x y :: rest) +
        (elimClosed ws listOne tsrc word nodes₀ IO nodes Rs).length ≤
      fuseNodesCut ws listOne tsrc rail nodes +
        (elimClosed ws listOne tsrc word nodes₀ IO (X.fuseNF F ws pa p x y :: rest) (Rs.erase p.1)).length +
        (4 * (nodes.flatMap Prod.fst).length + 12) := by
  obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hs
  have h1 := List.Perm.flatMap_right Prod.fst perm
  simp only [List.flatMap_cons] at h1
  have nd3 : (x.1 ++ (y.1 ++ rest.flatMap Prod.fst)).Nodup := h1.nodup_iff.mp h.nodup_ports
  have ndx : x.1.Nodup := (List.nodup_append.mp nd3).1
  have ndy : y.1.Nodup := (List.nodup_append.mp (List.nodup_append.mp nd3).2.1).1
  have dxy : ∀ q ∈ x.1, q ∉ y.1 := fun q hq hq' =>
    (List.nodup_append.mp nd3).2.2 q hq q (List.mem_append_left _ hq') rfl
  have dxr : ∀ q ∈ x.1, ∀ w ∈ rest, q ∉ w.1 := fun q hq w hw hq' =>
    (List.nodup_append.mp nd3).2.2 q hq q (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hw, hq'⟩)) rfl
  have dyr : ∀ q ∈ y.1, ∀ w ∈ rest, q ∉ w.1 := fun q hq w hw hq' =>
    (List.nodup_append.mp (List.nodup_append.mp nd3).2.1).2.2 q hq q (List.mem_flatMap.mpr ⟨w, hw, hq'⟩) rfl
  have inX : x ∈ nodes := perm.symm.subset List.mem_cons_self
  have inY : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have inR : ∀ w ∈ rest, w ∈ nodes := fun w hw =>
    perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
  have portOf : ∀ {w}, w ∈ nodes → ∀ {q}, q ∈ w.1 → q ∈ nodes.flatMap Prod.fst :=
    fun {w} hw {_} hq => List.mem_flatMap.mpr ⟨w, hw, hq⟩
  have curOf : ∀ {w b}, w ∈ nodes → b ∈ fuseRowSlots word w.1 → b ∈ fuseRowSlots word (nodes.flatMap Prod.fst) :=
    fun hw hb => mem_fuseRowSlots_flatMap.mpr ⟨_, hw, hb⟩
  obtain ⟨Vx, rx⟩ := h.rep inX
  obtain ⟨Vy, ry⟩ := h.rep inY
  have hx : ∀ q ∈ x.1, q.1 ∈ es := h.row_es inX
  have hy : ∀ q ∈ y.1, q.1 ∈ es := h.row_es inY
  -- the rotated nodes and the row of their juxtaposition
  have rx' := FoldedExtraction.NFRep.rotK fits pf (x.1.idxOf p) x hx rx
  have ry' := FoldedExtraction.NFRep.rotK fits pf (y.1.idxOf (Direct.mate p) + 1) y hy ry
  have ex : (X.rotKNF F ws pa (x.1.idxOf p) x).1 = p :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail := by
    rw [FoldedExtraction.rotKNF_fst, rotate_idxOf hp, List.tail_cons]
  have ey : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1 =
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++ [Direct.mate p] := by
    have hlt := List.idxOf_lt_length_of_mem hq
    rw [FoldedExtraction.rotKNF_fst, List.rotate_eq_drop_append_take (by omega), List.take_add_one,
      List.getElem?_eq_getElem hlt, List.getElem_idxOf]
    simp [List.dropLast_append_of_ne_nil]
  have hrx : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1, q.1 ∈ es := by
    rw [FoldedExtraction.rotKNF_fst]; exact fun q hq' => hx q ((List.rotate_perm _ _).subset hq')
  have hry : ∀ q ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1, q.1 ∈ es := by
    rw [FoldedExtraction.rotKNF_fst]; exact fun q hq' => hy q ((List.rotate_perm _ _).subset hq')
  have row : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1 ++ (X.rotKNF F ws pa (x.1.idxOf p) x).1 =
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
        ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) ::
          (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail) := by
    conv_lhs => rw [ey, ex]
    simp [Direct.mate]
  have rowSub : ∀ r ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
      ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail),
      r ∈ y.1 ∨ r ∈ x.1 := by
    intro r hr
    rw [← row, FoldedExtraction.rotKNF_fst, FoldedExtraction.rotKNF_fst] at hr
    rcases List.mem_append.mp hr with h' | h'
    · exact Or.inl ((List.rotate_perm _ _).subset h')
    · exact Or.inr ((List.rotate_perm _ _).subset h')
  have hrow : ∀ r ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
      ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail),
      r.1 ∈ es := by
    intro r hr
    rcases rowSub r hr with h' | h'
    · exact hy r h'
    · exact hx r h'
  have ndrow : ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
      ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) ::
        (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail)).Nodup := by
    rw [← row, FoldedExtraction.rotKNF_fst, FoldedExtraction.rotKNF_fst]
    exact (((List.rotate_perm _ _).append (List.rotate_perm _ _))).nodup_iff.mpr
      (List.nodup_append.mpr ⟨ndy, ndx, fun c hc d hd e => dxy d hd (e ▸ hc)⟩)
  have rT := FoldedExtraction.NFRep.tensor X fits pf hry ry' rx'
  rw [row] at rT
  have hwx := hw x inX
  have hwy := hw y inY
  have hwrx := FoldedExtraction.within_rotKNF (ws := ws) X hF hpa (x.1.idxOf p) x hwx
  have hwry := FoldedExtraction.within_rotKNF (ws := ws) X hF hpa (y.1.idxOf (Direct.mate p) + 1) y hwy
  have hwT := FoldedExtraction.within_tensorPay (ws := ws) X hF hwry hwrx
  obtain ⟨cs, csNd, csRow, csClosed, csInj, hcap⟩ :=
    X.cutCount_capNFPay_le listOne tsrc rail fits pf hF hpa hrow ndrow rT hwT
  -- the circle cuts of the fused node
  have e2 : ((Direct.mate p).1, !(Direct.mate p).2) = p := by simp
  rw [e2] at hcap
  have htens := X.cutCount_tensorPay_le listOne tsrc rail fits pf hF hry ry' rx' hwry hwrx
  have hrotx := X.cutCount_rotKNF_le listOne tsrc rail fits pf htr hF hpa (x.1.idxOf p) x hx rx hwx
  have hroty := X.cutCount_rotKNF_le listOne tsrc rail fits pf htr hF hpa (y.1.idxOf (Direct.mate p) + 1) y hy ry
    hwy
  have hlen : x.1.length + y.1.length ≤ (nodes.flatMap Prod.fst).length := by
    rw [h1.length_eq]; simp only [List.length_append]; omega
  have hkx := List.idxOf_lt_length_of_mem hp
  have hky := List.idxOf_lt_length_of_mem hq
  have hfn : (X.fuseNF F ws pa p x y).2.map = (FoldedExtraction.capNFPay F pa p
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail
      (X.tensorPay F ws (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).2
        (X.rotKNF F ws pa (x.1.idxOf p) x).2)).map := rfl
  -- the closed classes
  let C : (ℕ × Bool) × ℕ → Prop := fun a => a ∈ fuseRowSlots word x.1 ∨ a ∈ fuseRowSlots word y.1
  let E3 : (ℕ × Bool) × ℕ → (ℕ × Bool) × ℕ → Prop := fun c d =>
    NFConn ws listOne tsrc word x c d ∨ NFConn ws listOne tsrc word y c d ∨ RibbonEdge word p.1 c d
  have curC : ∀ {b}, C b → b ∈ fuseRowSlots word (nodes.flatMap Prod.fst) := by
    rintro b (hb | hb)
    · exact curOf inX hb
    · exact curOf inY hb
  have hKO : ∀ a b, C a → C b → Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a b →
      Relation.EqvGen E3 a b := by
    rintro a b (ha | ha) hb hab
    · exact Relation.EqvGen.rel _ _ (Or.inl (hJ x inX a ha b (curC hb) hab).2)
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (hJ y inY a ha b (curC hb) hab).2))
  have hE : ∀ a b, RibbonEdge word p.1 a b → C a ∧ C b ∧ Relation.EqvGen E3 a b := by
    intro a b he
    obtain ⟨hends, hla, hlb⟩ := ribbonEdge_slots he
    refine ⟨?_, ?_, Relation.EqvGen.rel _ _ (Or.inr (Or.inr he))⟩
    · rcases hends with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl (mem_fuseRowSlots.mpr ⟨e1 ▸ hp, hla⟩)
      · exact Or.inr (mem_fuseRowSlots.mpr ⟨e1 ▸ hq, hla⟩)
    · rcases hends with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact Or.inr (mem_fuseRowSlots.mpr ⟨e2 ▸ hq, hlb⟩)
      · exact Or.inl (mem_fuseRowSlots.mpr ⟨e2 ▸ hp, hlb⟩)
  have hR' : ∀ c d, ElimJoin ws listOne tsrc word nodes₀ IO (Rs.erase p.1) c d →
      ElimJoin ws listOne tsrc word nodes₀ IO Rs c d ∨ RibbonEdge word p.1 c d := by
    rintro c d (hc | ⟨e, he, hn, hr⟩)
    · exact Or.inl (Or.inl hc)
    · by_cases hep : e = p.1
      · subst hep
        exact Or.inr hr
      · exact Or.inl (Or.inr ⟨e, he, fun hm => hn ((List.mem_erase_of_ne hep).mpr hm), hr⟩)
  have merge : ∀ {a b}, Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO (Rs.erase p.1)) a b →
      ((∃ a', C a' ∧ Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a a') ↔
        (∃ b', C b' ∧ Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) b b')) ∧
      (∀ a' b', C a' → C b' → Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a a' →
        Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) b b' → Relation.EqvGen E3 a' b') ∧
      ((¬ ∃ a', C a' ∧ Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a a') →
        Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a b) := fun hab =>
    eqvGen_merge (Q := Relation.EqvGen E3) (C := C) hR' (fun a b h => Relation.EqvGen.symm a b h)
      (fun a b c h₁ h₂ => Relation.EqvGen.trans a b c h₁ h₂) hKO hE hab
  -- a chain of the two nodes and the ribbon is a chain of the juxtaposition and the ribbon
  have toE2 : ∀ {c d}, Relation.EqvGen E3 c d → Relation.EqvGen (fun c d =>
      NFConn ws listOne tsrc word ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
        ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail),
        X.tensorPay F ws (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).2
          (X.rotKNF F ws pa (x.1.idxOf p) x).2) c d ∨ RibbonEdge word (Direct.mate p).1 c d) c d := by
    intro c d hcd
    have htgtY : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).2.map.tgt ws =
        ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.map pa).flatMap ws.word := by
      obtain ⟨G, hN, -⟩ := ry'
      exact hN.1.2.1
    refine eqvGen_image id (fun c d hcd => Relation.EqvGen.rel _ _ ?_) hcd
    rcases hcd with h' | h' | h'
    · left
      rw [← row]
      exact X.nfConn_tensorPay_right listOne tsrc pf hry htgtY
        (X.nfConn_rotKNF listOne tsrc fits pf htr _ x hx rx h')
    · left
      rw [← row]
      exact X.nfConn_tensorPay_left listOne tsrc (X.nfConn_rotKNF listOne tsrc fits pf htr _ y hy ry h')
    · exact Or.inr h'
  have rowC : ∀ {c}, c ∈ fuseRowSlots word ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
      ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) ::
        (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail)) → C c := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := mem_fuseRowSlots.mp hc
    rcases rowSub _ hc1 with h' | h'
    · exact Or.inr (mem_fuseRowSlots.mpr ⟨h', hc2⟩)
    · exact Or.inl (mem_fuseRowSlots.mpr ⟨h', hc2⟩)
  have zSub : ∀ r ∈ (X.fuseNF F ws pa p x y).1, r ∈ x.1 ∨ r ∈ y.1 := by
    intro r hr
    rw [FoldedExtraction.fuseNF_fst hp hq] at hr
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | (hr | hr)
    · exact Or.inr (List.mem_of_mem_drop hr)
    · exact Or.inr (List.mem_of_mem_take hr)
    · exact Or.inl (List.mem_of_mem_drop hr)
    · exact Or.inl (List.mem_of_mem_take hr)
  have curNew : ∀ {b}, b ∈ fuseRowSlots word ((X.fuseNF F ws pa p x y :: rest).flatMap Prod.fst) →
      (C b ∧ b ∈ fuseRowSlots word (X.fuseNF F ws pa p x y).1) ∨ ∃ w' ∈ rest, b ∈ fuseRowSlots word w'.1 := by
    intro b hb
    obtain ⟨w', hw', hbw'⟩ := mem_fuseRowSlots_flatMap.mp hb
    rcases List.mem_cons.mp hw' with rfl | hw'
    · refine Or.inl ⟨?_, hbw'⟩
      obtain ⟨hb1, hb2⟩ := mem_fuseRowSlots.mp hbw'
      rcases zSub _ hb1 with h' | h'
      · exact Or.inl (mem_fuseRowSlots.mpr ⟨h', hb2⟩)
      · exact Or.inr (mem_fuseRowSlots.mpr ⟨h', hb2⟩)
    · exact Or.inr ⟨w', hw', hbw'⟩
  have offC : ∀ {w' c}, w' ∈ rest → c ∈ fuseRowSlots word w'.1 → ¬ C c := by
    rintro w' c hw' hc (hc' | hc')
    · exact dxr _ (mem_fuseRowSlots.mp hc').1 w' hw' (mem_fuseRowSlots.mp hc).1
    · exact dyr _ (mem_fuseRowSlots.mp hc').1 w' hw' (mem_fuseRowSlots.mp hc).1
  have hcc := length_closedReps_add_le (cs := cs) (nodup_fuseRowSlots word hnd₀)
    (R := Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs))
    (R' := Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO (Rs.erase p.1)))
    (cur := fuseRowSlots word (nodes.flatMap Prod.fst))
    (cur' := fuseRowSlots word ((X.fuseNF F ws pa p x y :: rest).flatMap Prod.fst))
    (fun a => Relation.EqvGen.refl a) (fun a b h => Relation.EqvGen.symm a b h)
    (fun a b c h₁ h₂ => Relation.EqvGen.trans a b c h₁ h₂)
    (fun b hb => by
      rcases curNew hb with ⟨hCb, -⟩ | ⟨w', hw', hbw'⟩
      · exact curC hCb
      · exact curOf (inR w' hw') hbw')
    (fun c hc c' hcc' => (merge hcc').2.2 fun ⟨a', ha', hca'⟩ => hc a' (curC ha') hca')
    (fun c hc => by
      obtain ⟨hc1, hc2⟩ := mem_fuseRowSlots.mp (csRow c hc)
      rcases rowSub _ hc1 with h' | h'
      · exact mem_fuseRowSlots.mpr ⟨hsub _ (portOf inY h'), hc2⟩
      · exact mem_fuseRowSlots.mpr ⟨hsub _ (portOf inX h'), hc2⟩)
    (fun c hc => curC (rowC (csRow c hc)))
    (fun c hc b hb hcb => by
      have hCc := rowC (csRow c hc)
      obtain ⟨b', hb', hbb'⟩ := (merge hcb).1.mp ⟨c, hCc, Relation.EqvGen.refl _⟩
      rcases curNew hb with ⟨hCb, hbz⟩ | ⟨w', hw', hbw'⟩
      · have hE3 := (merge hcb).2.1 c b hCc hCb (Relation.EqvGen.refl _) (Relation.EqvGen.refl _)
        exact csClosed c hc b hbz (toE2 hE3)
      · exact offC hw' (hJ w' (inR w' hw') b hbw' b' (curC hb') hbb').1 hb')
    (fun c hc c' hc' hcc' => csInj c hc c' hc' (toE2 ((merge hcc').2.1 c c' (rowC (csRow c hc))
      (rowC (csRow c' hc')) (Relation.EqvGen.refl _) (Relation.EqvGen.refl _))))
    csNd
  -- the sums
  rw [fuseNodesCut_cons, fuseNodesCut_perm ws listOne tsrc rail perm, fuseNodesCut_cons, fuseNodesCut_cons, hfn]
  unfold elimClosed
  omega

/-- **A cap of a ribbon with adjacent ends at one node closes one circle per new closed class**
(Section 14): the capped node has at most the circle cuts of the node, four per rotation and one for each closed class
of the cap. -/
theorem circle_cap {cross : List ℕ} (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) (hF : F.Below ws.length) (hpa : ∀ q, pa q < ws.length)
    {nodes₀ nodes : List (List (ℕ × Bool) × NFPay K)} {IO Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z)
    (hJ : ElimJoins ws listOne tsrc word nodes₀ IO nodes Rs)
    (hsub : ∀ q ∈ nodes.flatMap Prod.fst, q ∈ nodes₀.flatMap Prod.fst) (hnd₀ : (nodes₀.flatMap Prod.fst).Nodup)
    (hw : ∀ x ∈ nodes, x.2.map.Within ws.length) {p : ℕ × Bool} {x : List (ℕ × Bool) × NFPay K}
    {rest : List (List (ℕ × Bool) × NFPay K)} (hs : capSplit nodes = some (p, x, rest)) :
    fuseNodesCut ws listOne tsrc rail (X.capLoopNF F ws pa p x :: rest) +
        (elimClosed ws listOne tsrc word nodes₀ IO nodes Rs).length ≤
      fuseNodesCut ws listOne tsrc rail nodes +
        (elimClosed ws listOne tsrc word nodes₀ IO (X.capLoopNF F ws pa p x :: rest) (Rs.erase p.1)).length +
        (4 * (nodes.flatMap Prod.fst).length + 12) := by
  obtain ⟨perm, hp, adj⟩ := capSplit_spec hs
  obtain ⟨R, hR⟩ := rotate_of_adjacentIn hp adj
  have h1 := List.Perm.flatMap_right Prod.fst perm
  simp only [List.flatMap_cons] at h1
  have nd2 : (x.1 ++ rest.flatMap Prod.fst).Nodup := h1.nodup_iff.mp h.nodup_ports
  have ndx : x.1.Nodup := (List.nodup_append.mp nd2).1
  have dxr : ∀ q ∈ x.1, ∀ w ∈ rest, q ∉ w.1 := fun q hq w hw hq' =>
    (List.nodup_append.mp nd2).2.2 q hq q (List.mem_flatMap.mpr ⟨w, hw, hq'⟩) rfl
  have inX : x ∈ nodes := perm.symm.subset List.mem_cons_self
  have inR : ∀ w ∈ rest, w ∈ nodes := fun w hw => perm.symm.subset (List.mem_cons_of_mem _ hw)
  have curOf : ∀ {w b}, w ∈ nodes → b ∈ fuseRowSlots word w.1 → b ∈ fuseRowSlots word (nodes.flatMap Prod.fst) :=
    fun hw hb => mem_fuseRowSlots_flatMap.mpr ⟨_, hw, hb⟩
  obtain ⟨Vx, rx⟩ := h.rep inX
  have hx : ∀ q ∈ x.1, q.1 ∈ es := h.row_es inX
  -- the rotated node
  have rx' := FoldedExtraction.NFRep.rotK fits pf (x.1.idxOf p) x hx rx
  have ex : (X.rotKNF F ws pa (x.1.idxOf p) x).1 = [] ++ p :: (p.1, !p.2) :: R := by
    rw [FoldedExtraction.rotKNF_fst, hR, List.nil_append]
  have rowSub : ∀ r ∈ [] ++ p :: (p.1, !p.2) :: R, r ∈ x.1 := by
    rw [← ex, FoldedExtraction.rotKNF_fst]; exact fun q hq' => (List.rotate_perm _ _).subset hq'
  have hrx : ∀ r ∈ [] ++ p :: (p.1, !p.2) :: R, r.1 ∈ es := fun r hr => hx r (rowSub r hr)
  have ndrow : ([] ++ p :: (p.1, !p.2) :: R).Nodup := by
    rw [← ex, FoldedExtraction.rotKNF_fst]; exact (List.rotate_perm _ _).nodup_iff.mpr ndx
  rw [ex] at rx'
  have hwx := hw x inX
  have hwrx := FoldedExtraction.within_rotKNF (ws := ws) X hF hpa (x.1.idxOf p) x hwx
  obtain ⟨cs, csNd, csRow, csClosed, csInj, hcap⟩ :=
    X.cutCount_capNFPay_le listOne tsrc rail fits pf hF hpa hrx ndrow rx' hwrx
  have hrotx := X.cutCount_rotKNF_le listOne tsrc rail fits pf htr hF hpa (x.1.idxOf p) x hx rx hwx
  have hkx := List.idxOf_lt_length_of_mem hp
  have hlen : x.1.length ≤ (nodes.flatMap Prod.fst).length := by
    rw [h1.length_eq]; simp only [List.length_append]; omega
  have e1 : (X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2 = R := by rw [ex]; rfl
  have hfn : (X.capLoopNF F ws pa p x).2.map = (FoldedExtraction.capNFPay F pa (p.1, !p.2) [] R
      (X.rotKNF F ws pa (x.1.idxOf p) x).2).map := by
    show (FoldedExtraction.capNFPay F pa (Direct.mate p) [] ((X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2)
      (X.rotKNF F ws pa (x.1.idxOf p) x).2).map = _
    rw [e1]
  have fst : (X.capLoopNF F ws pa p x).1 = R := e1
  -- the closed classes
  let C : (ℕ × Bool) × ℕ → Prop := fun a => a ∈ fuseRowSlots word x.1
  let E2 : (ℕ × Bool) × ℕ → (ℕ × Bool) × ℕ → Prop := fun c d =>
    NFConn ws listOne tsrc word x c d ∨ RibbonEdge word p.1 c d
  have hq : Direct.mate p ∈ x.1 := rowSub _ (by simp [Direct.mate])
  have hKO : ∀ a b, C a → C b → Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a b →
      Relation.EqvGen E2 a b := fun a b ha hb hab =>
    Relation.EqvGen.rel _ _ (Or.inl (hJ x inX a ha b (curOf inX hb) hab).2)
  have hE : ∀ a b, RibbonEdge word p.1 a b → C a ∧ C b ∧ Relation.EqvGen E2 a b := by
    intro a b he
    obtain ⟨hends, hla, hlb⟩ := ribbonEdge_slots he
    refine ⟨?_, ?_, Relation.EqvGen.rel _ _ (Or.inr he)⟩
    · rcases hends with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact mem_fuseRowSlots.mpr ⟨e1 ▸ hp, hla⟩
      · exact mem_fuseRowSlots.mpr ⟨e1 ▸ hq, hla⟩
    · rcases hends with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact mem_fuseRowSlots.mpr ⟨e2 ▸ hq, hlb⟩
      · exact mem_fuseRowSlots.mpr ⟨e2 ▸ hp, hlb⟩
  have hR' : ∀ c d, ElimJoin ws listOne tsrc word nodes₀ IO (Rs.erase p.1) c d →
      ElimJoin ws listOne tsrc word nodes₀ IO Rs c d ∨ RibbonEdge word p.1 c d := by
    rintro c d (hc | ⟨e, he, hn, hr⟩)
    · exact Or.inl (Or.inl hc)
    · by_cases hep : e = p.1
      · subst hep
        exact Or.inr hr
      · exact Or.inl (Or.inr ⟨e, he, fun hm => hn ((List.mem_erase_of_ne hep).mpr hm), hr⟩)
  have merge : ∀ {a b}, Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO (Rs.erase p.1)) a b →
      ((∃ a', C a' ∧ Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a a') ↔
        (∃ b', C b' ∧ Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) b b')) ∧
      (∀ a' b', C a' → C b' → Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a a' →
        Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) b b' → Relation.EqvGen E2 a' b') ∧
      ((¬ ∃ a', C a' ∧ Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a a') →
        Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs) a b) := fun hab =>
    eqvGen_merge (Q := Relation.EqvGen E2) (C := C) hR' (fun a b h => Relation.EqvGen.symm a b h)
      (fun a b c h₁ h₂ => Relation.EqvGen.trans a b c h₁ h₂) hKO hE hab
  have toE2 : ∀ {c d}, Relation.EqvGen E2 c d → Relation.EqvGen (fun c d =>
      NFConn ws listOne tsrc word ([] ++ p :: (p.1, !p.2) :: R, (X.rotKNF F ws pa (x.1.idxOf p) x).2) c d ∨
        RibbonEdge word p.1 c d) c d := by
    intro c d hcd
    refine eqvGen_image id (fun c d hcd => Relation.EqvGen.rel _ _ ?_) hcd
    rcases hcd with h' | h'
    · left
      rw [← ex]
      exact X.nfConn_rotKNF listOne tsrc fits pf htr _ x hx rx h'
    · exact Or.inr h'
  have rowC : ∀ {c}, c ∈ fuseRowSlots word ([] ++ p :: (p.1, !p.2) :: R) → C c := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := mem_fuseRowSlots.mp hc
    exact mem_fuseRowSlots.mpr ⟨rowSub _ hc1, hc2⟩
  have curNew : ∀ {b}, b ∈ fuseRowSlots word ((X.capLoopNF F ws pa p x :: rest).flatMap Prod.fst) →
      (C b ∧ b ∈ fuseRowSlots word ([] ++ R)) ∨ ∃ w' ∈ rest, b ∈ fuseRowSlots word w'.1 := by
    intro b hb
    obtain ⟨w', hw', hbw'⟩ := mem_fuseRowSlots_flatMap.mp hb
    rcases List.mem_cons.mp hw' with rfl | hw'
    · rw [fst] at hbw'
      obtain ⟨hb1, hb2⟩ := mem_fuseRowSlots.mp hbw'
      exact Or.inl ⟨mem_fuseRowSlots.mpr ⟨rowSub _ (by simp [hb1]), hb2⟩, by simpa using hbw'⟩
    · exact Or.inr ⟨w', hw', hbw'⟩
  have offC : ∀ {w' c}, w' ∈ rest → c ∈ fuseRowSlots word w'.1 → ¬ C c := fun hw' hc hc' =>
    dxr _ (mem_fuseRowSlots.mp hc').1 _ hw' (mem_fuseRowSlots.mp hc).1
  have hcc := length_closedReps_add_le (cs := cs) (nodup_fuseRowSlots word hnd₀)
    (R := Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO Rs))
    (R' := Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO (Rs.erase p.1)))
    (cur := fuseRowSlots word (nodes.flatMap Prod.fst))
    (cur' := fuseRowSlots word ((X.capLoopNF F ws pa p x :: rest).flatMap Prod.fst))
    (fun a => Relation.EqvGen.refl a) (fun a b h => Relation.EqvGen.symm a b h)
    (fun a b c h₁ h₂ => Relation.EqvGen.trans a b c h₁ h₂)
    (fun b hb => by
      rcases curNew hb with ⟨hCb, -⟩ | ⟨w', hw', hbw'⟩
      · exact curOf inX hCb
      · exact curOf (inR w' hw') hbw')
    (fun c hc c' hcc' => (merge hcc').2.2 fun ⟨a', ha', hca'⟩ => hc a' (curOf inX ha') hca')
    (fun c hc => by
      obtain ⟨hc1, hc2⟩ := mem_fuseRowSlots.mp (csRow c hc)
      exact mem_fuseRowSlots.mpr ⟨hsub _ (List.mem_flatMap.mpr ⟨x, inX, rowSub _ hc1⟩), hc2⟩)
    (fun c hc => curOf inX (rowC (csRow c hc)))
    (fun c hc b hb hcb => by
      have hCc := rowC (csRow c hc)
      obtain ⟨b', hb', hbb'⟩ := (merge hcb).1.mp ⟨c, hCc, Relation.EqvGen.refl _⟩
      rcases curNew hb with ⟨hCb, hbz⟩ | ⟨w', hw', hbw'⟩
      · have hE2 := (merge hcb).2.1 c b hCc hCb (Relation.EqvGen.refl _) (Relation.EqvGen.refl _)
        exact csClosed c hc b hbz (toE2 hE2)
      · exact offC hw' (hJ w' (inR w' hw') b hbw' b' (curOf inX hb') hbb').1 hb')
    (fun c hc c' hc' hcc' => csInj c hc c' hc' (toE2 ((merge hcc').2.1 c c' (rowC (csRow c hc))
      (rowC (csRow c' hc')) (Relation.EqvGen.refl _) (Relation.EqvGen.refl _))))
    csNd
  rw [fuseNodesCut_cons, fuseNodesCut_perm ws listOne tsrc rail perm, fuseNodesCut_cons, hfn]
  unfold elimClosed
  omega

/-- The ports of the nodes after a step are ports of the nodes before. -/
theorem ports_elimStepNF_sub {nodes : List (List (ℕ × Bool) × NFPay K)} :
    ∀ q ∈ (X.elimStepNF F ws pa nodes).flatMap Prod.fst, q ∈ nodes.flatMap Prod.fst := by
  intro r hr
  unfold FoldedExtraction.elimStepNF at hr
  cases hf : fuseSplit nodes with
  | some v =>
    obtain ⟨p, x, y, rest⟩ := v
    rw [hf] at hr
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have h1 := List.Perm.flatMap_right Prod.fst perm
    refine h1.symm.subset ?_
    simp only [List.flatMap_cons, List.mem_append] at hr ⊢
    rcases hr with hr | hr
    · rw [FoldedExtraction.fuseNF_fst hp hq] at hr
      simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | (hr | hr)
      · exact Or.inr (Or.inl (List.mem_of_mem_drop hr))
      · exact Or.inr (Or.inl (List.mem_of_mem_take hr))
      · exact Or.inl (List.mem_of_mem_drop hr)
      · exact Or.inl (List.mem_of_mem_take hr)
    · exact Or.inr (Or.inr hr)
  | none =>
    rw [hf] at hr
    cases hc : capSplit nodes with
    | some v =>
      obtain ⟨p, x, rest⟩ := v
      rw [hc] at hr
      obtain ⟨perm, hp, -⟩ := capSplit_spec hc
      have h1 := List.Perm.flatMap_right Prod.fst perm
      refine h1.symm.subset ?_
      simp only [List.flatMap_cons, List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · simp only [FoldedExtraction.capLoopNF, FoldedExtraction.rotKNF_fst] at hr
        exact Or.inl ((List.rotate_perm _ _).subset (List.mem_of_mem_drop hr))
      · exact Or.inr hr
    | none =>
      rw [hc] at hr
      exact hr

/-- **One step of the elimination closes one circle per new closed class**, besides a bounded number of circle cuts. -/
theorem circle_step {cross : List ℕ} (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) (hF : F.Below ws.length) (hpa : ∀ q, pa q < ws.length)
    {nodes₀ nodes : List (List (ℕ × Bool) × NFPay K)} {IO Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z)
    (hJ : ElimJoins ws listOne tsrc word nodes₀ IO nodes Rs)
    (hsub : ∀ q ∈ nodes.flatMap Prod.fst, q ∈ nodes₀.flatMap Prod.fst) (hnd₀ : (nodes₀.flatMap Prod.fst).Nodup)
    (hw : ∀ x ∈ nodes, x.2.map.Within ws.length) :
    ∃ Rs', T.FuseNet X ws pa word S es (X.elimStepNF F ws pa nodes) Rs' Bd Z ∧
      ElimJoins ws listOne tsrc word nodes₀ IO (X.elimStepNF F ws pa nodes) Rs' ∧
      fuseNodesCut ws listOne tsrc rail (X.elimStepNF F ws pa nodes) +
          (elimClosed ws listOne tsrc word nodes₀ IO nodes Rs).length ≤
        fuseNodesCut ws listOne tsrc rail nodes +
          (elimClosed ws listOne tsrc word nodes₀ IO (X.elimStepNF F ws pa nodes) Rs').length +
          (4 * (nodes.flatMap Prod.fst).length + 12) := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some v =>
    obtain ⟨p, x, y, rest⟩ := v
    exact ⟨_, h.fuse fits pf hf, elimJoins_fuse fits pf htr h hJ hf,
      circle_fuse rail fits pf htr hF hpa h hJ hsub hnd₀ hw hf⟩
  | none =>
    cases hc : capSplit nodes with
    | some v =>
      obtain ⟨p, x, rest⟩ := v
      exact ⟨_, h.cap fits pf hc, elimJoins_cap fits pf htr h hJ hc,
        circle_cap rail fits pf htr hF hpa h hJ hsub hnd₀ hw hc⟩
    | none =>
      refine ⟨Rs, h, hJ, ?_⟩
      show fuseNodesCut ws listOne tsrc rail nodes + (elimClosed ws listOne tsrc word nodes₀ IO nodes Rs).length ≤
        fuseNodesCut ws listOne tsrc rail nodes + (elimClosed ws listOne tsrc word nodes₀ IO nodes Rs).length + _
      omega

/-- **The elimination keeps the circle cuts of the nodes** at most those at the start, one for each closed class and
a bounded number per step (Section 14). -/
theorem circle_eliminate {cross : List ℕ} (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) (hF : F.Below ws.length) (hpa : ∀ q, pa q < ws.length)
    {nodes₀ : List (List (ℕ × Bool) × NFPay K)} {IO : List ℕ} {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K}
    (hnd₀ : (nodes₀.flatMap Prod.fst).Nodup) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)) (Rs : List ℕ) (c : ℕ),
      T.FuseNet X ws pa word S es nodes Rs Bd Z → ElimJoins ws listOne tsrc word nodes₀ IO nodes Rs →
      (∀ q ∈ nodes.flatMap Prod.fst, q ∈ nodes₀.flatMap Prod.fst) → (∀ x ∈ nodes, x.2.map.Within ws.length) →
      fuseNodesCut ws listOne tsrc rail nodes ≤ fuseNodesCut ws listOne tsrc rail nodes₀ +
        (elimClosed ws listOne tsrc word nodes₀ IO nodes Rs).length +
        (4 * (nodes₀.flatMap Prod.fst).length + 12) * c →
      ∃ Rs', T.FuseNet X ws pa word S es (X.eliminateNF F ws pa k nodes) Rs' Bd Z ∧
        ElimJoins ws listOne tsrc word nodes₀ IO (X.eliminateNF F ws pa k nodes) Rs' ∧
        fuseNodesCut ws listOne tsrc rail (X.eliminateNF F ws pa k nodes) ≤
          fuseNodesCut ws listOne tsrc rail nodes₀ +
            (elimClosed ws listOne tsrc word nodes₀ IO (X.eliminateNF F ws pa k nodes) Rs').length +
            (4 * (nodes₀.flatMap Prod.fst).length + 12) * (c + k)
  | 0, nodes, Rs, c, h, hJ, _, _, hc => ⟨Rs, h, hJ, by rw [Nat.add_zero]; exact hc⟩
  | k + 1, nodes, Rs, c, h, hJ, hsub, hw, hc => by
    obtain ⟨Rs', h', hJ', hstep⟩ := circle_step rail fits pf htr hF hpa h hJ hsub hnd₀ hw
    have hP : (nodes.flatMap Prod.fst).length ≤ (nodes₀.flatMap Prod.fst).length :=
      (h.nodup_ports.subperm hsub).length_le
    have hc' : fuseNodesCut ws listOne tsrc rail (X.elimStepNF F ws pa nodes) ≤
        fuseNodesCut ws listOne tsrc rail nodes₀ +
          (elimClosed ws listOne tsrc word nodes₀ IO (X.elimStepNF F ws pa nodes) Rs').length +
          (4 * (nodes₀.flatMap Prod.fst).length + 12) * (c + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hres := circle_eliminate fits pf htr hF hpa hnd₀ k (X.elimStepNF F ws pa nodes) Rs' (c + 1) h' hJ'
      (fun q hq => hsub q (ports_elimStepNF_sub q hq))
      (FoldedExtraction.within_elimStepNF (ws := ws) X hF hpa hw) hc'
    rw [show c + (k + 1) = c + 1 + k by omega]
    exact hres

end ReplayTable

end SymPlGH.Record.Direct
