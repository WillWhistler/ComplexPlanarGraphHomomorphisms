module

public import SymPlGH.Even.Direct.FuseConnRot

/-!
# The strands of the nodes of the fusion between the letters of their ports

Lemma 14.23 (the fusion of a disk is a planar elimination of its nodes, each step contracting a ribbon between two
nodes or closing a ribbon whose two ends are adjacent at one node) and Lemma 14.23.

A node of the fusion reads at its target the words of the ports of its row, the letters of the port `q` being its slots
`(q, k)` (`fuseRowSlots`). The node joins two slots when its map joins their places (`NFConn`). A rotation of the first
port to the end joins the slots the node joined (`nfConn_rotPay`, `nfConn_rotKNF`), and so does the juxtaposition of
two nodes (`nfConn_tensorPay_left`, `nfConn_tensorPay_right`). The cap of the two ends of a ribbon at adjacent ports
joins two slots off the ribbon whenever they are joined through the node and the ribbon, a letter of the ribbon read at
one end joined to the same letter read at the other end (`RibbonEdge`, `nfConn_capNFPay`). So the fusion of two nodes
along a ribbon and the cap of a ribbon at one node join what the nodes and the ribbon join (`nfConn_fuseNF`,
`nfConn_capLoopNF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Slots -/

/-- **The slots of a port**: the letters of its ribbon, in the order the port reads them. -/
def fuseSlots (word : ℕ → Word) (q : ℕ × Bool) : List ((ℕ × Bool) × ℕ) :=
  (List.range (word q.1).length).map fun k => (q, k)

/-- **The slots of a row of ports.** -/
def fuseRowSlots (word : ℕ → Word) (row : List (ℕ × Bool)) : List ((ℕ × Bool) × ℕ) := row.flatMap (fuseSlots word)

/-- **A letter of a ribbon read at one end and the same letter read at the other end**: the slot `k` of one port of the
ribbon `e` and the slot `|e| - 1 - k` of the other. -/
def RibbonEdge (word : ℕ → Word) (e : ℕ) (a b : (ℕ × Bool) × ℕ) : Prop :=
  a.1.1 = e ∧ b.1.1 = e ∧ b.1.2 = !a.1.2 ∧ a.2 < (word e).length ∧ b.2 = (word e).length - 1 - a.2

/-- Ribbon edges are symmetric. -/
theorem RibbonEdge.symm {word : ℕ → Word} {e : ℕ} {a b : (ℕ × Bool) × ℕ} (h : RibbonEdge word e a b) :
    RibbonEdge word e b a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h2, h1, by rw [h3]; simp, by omega, by omega⟩

/-- There is one slot per letter of the port word. -/
theorem length_fuseSlots (word : ℕ → Word) (q : ℕ × Bool) : (fuseSlots word q).length = (word q.1).length := by
  simp [fuseSlots]

/-- There is one row slot per letter of the row word. -/
theorem length_fuseRowSlots (word : ℕ → Word) (row : List (ℕ × Bool)) :
    (fuseRowSlots word row).length = (row.map fun q => (word q.1).length).sum := by
  induction row with
  | nil => rfl
  | cons q row ih => simp [fuseRowSlots, length_fuseSlots] at ih ⊢

/-- The slots of a concatenated row are the concatenated slots. -/
theorem fuseRowSlots_append (word : ℕ → Word) (r₁ r₂ : List (ℕ × Bool)) :
    fuseRowSlots word (r₁ ++ r₂) = fuseRowSlots word r₁ ++ fuseRowSlots word r₂ := by
  simp [fuseRowSlots]

/-- The slots of a row headed by a port start with the slots of the port. -/
theorem fuseRowSlots_cons (word : ℕ → Word) (q : ℕ × Bool) (row : List (ℕ × Bool)) :
    fuseRowSlots word (q :: row) = fuseSlots word q ++ fuseRowSlots word row := by
  simp [fuseRowSlots]

/-- A slot of a port is the port with an index below the length of its word. -/
theorem mem_fuseSlots {word : ℕ → Word} {q : ℕ × Bool} {a : (ℕ × Bool) × ℕ} :
    a ∈ fuseSlots word q ↔ a.1 = q ∧ a.2 < (word q.1).length := by
  obtain ⟨q', k⟩ := a
  simp only [fuseSlots, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk, rfl, rfl⟩
    exact ⟨rfl, hk⟩
  · rintro ⟨rfl, hk⟩
    exact ⟨k, hk, rfl, rfl⟩

/-- A row slot is a port of the row with an index below the length of its word. -/
theorem mem_fuseRowSlots {word : ℕ → Word} {row : List (ℕ × Bool)} {a : (ℕ × Bool) × ℕ} :
    a ∈ fuseRowSlots word row ↔ a.1 ∈ row ∧ a.2 < (word a.1.1).length := by
  simp only [fuseRowSlots, List.mem_flatMap, mem_fuseSlots]
  constructor
  · rintro ⟨q, hq, rfl, hk⟩
    exact ⟨hq, hk⟩
  · rintro ⟨hq, hk⟩
    exact ⟨a.1, hq, rfl, hk⟩

/-- The slot at an index in range is the port with that index. -/
theorem getElem?_fuseSlots {word : ℕ → Word} {q : ℕ × Bool} {k : ℕ} (hk : k < (word q.1).length) :
    (fuseSlots word q)[k]? = some (q, k) := by
  simp [fuseSlots, hk]

/-- The slots of a row with distinct ports are distinct. -/
theorem nodup_fuseRowSlots (word : ℕ → Word) {row : List (ℕ × Bool)} (nd : row.Nodup) :
    (fuseRowSlots word row).Nodup := by
  induction row with
  | nil => exact List.nodup_nil
  | cons q row ih =>
      rw [fuseRowSlots_cons]
      refine List.nodup_append.mpr ⟨?_, ih (List.nodup_cons.mp nd).2, ?_⟩
      · exact (List.nodup_range).map (fun a b h => by simpa using h)
      · intro a ha b hb e
        subst e
        have h1 := (mem_fuseSlots.mp ha).1
        have h2 := (mem_fuseRowSlots.mp hb).1
        rw [h1] at h2
        exact (List.nodup_cons.mp nd).1 h2

/-- **The slots of a row with its first port rotated to the end**: the slot `j` of the row is the slot
`rotIdx |p| |rest| j` of the rotated row. -/
theorem getElem?_fuseRowSlots_rot (word : ℕ → Word) (p : ℕ × Bool) (rest : List (ℕ × Bool)) {j : ℕ}
    (hj : j < (fuseRowSlots word (p :: rest)).length) :
    (fuseRowSlots word (rest ++ [p]))[rotIdx (word p.1).length (fuseRowSlots word rest).length j]? =
      (fuseRowSlots word (p :: rest))[j]? := by
  have e1 : fuseRowSlots word (rest ++ [p]) = fuseRowSlots word rest ++ fuseSlots word p := by
    simp [fuseRowSlots]
  rw [fuseRowSlots_cons, List.length_append, length_fuseSlots] at hj
  rw [e1, fuseRowSlots_cons]
  unfold rotIdx
  by_cases h : j < (word p.1).length
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by rw [length_fuseSlots]; exact h)]
    congr 1
    omega
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by rw [length_fuseSlots]; omega),
      length_fuseSlots]

/-- An element of a list without repetitions at a position has that position. -/
theorem idxOf_eq_of_getElem? {α : Type} [DecidableEq α] {l : List α} (nd : l.Nodup) {k : ℕ} {a : α}
    (h : l[k]? = some a) : l.idxOf a = k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact nd.idxOf_getElem k hk

/-! ## The cap of a block of the target -/

/-- The place of the target of a map with a block of `2n` places after its first `l` places, the block removed. -/
def capBlockIdx (l n i : ℕ) : ℕ := if i < l then i else i + 2 * n

/-- **Two places of a block of `2n` places after `l` places joined by the genuine cap of the block.** -/
def CapBlockPair (l n u v : ℕ) : Prop := l ≤ u ∧ u < l + 2 * n ∧ v = 2 * l + 2 * n - 1 - u

/-- **A relation along a map of points generates the image relation**, when each step maps into the generated
relation. -/
theorem eqvGen_image {α β : Type} {R : α → α → Prop} {R' : β → β → Prop} (f : α → β)
    (hf : ∀ a b, R a b → Relation.EqvGen R' (f a) (f b)) {a b : α} (h : Relation.EqvGen R a b) :
    Relation.EqvGen R' (f a) (f b) := by
  induction h with
  | rel a b h => exact hf a b h
  | refl a => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The cap of a block of the target joins the places around the block that the map and the cap join**
(Section 14): the genuine cap of the word at `a'` closes the block `Pᵛ P` after the words at `ls`. -/
theorem conn_capAtE {e₀ a' : ℕ} {ls rs : List ℕ} {J : SymPlGH.Record.Direct.Expr} (empty : ws.word e₀ = [])
    {n : ℕ} (ha' : (ws.word a').length = n) {i i' : ℕ}
    (hi : i < (ls.flatMap ws.word).length + (rs.flatMap ws.word).length)
    (hi' : i' < (ls.flatMap ws.word).length + (rs.flatMap ws.word).length)
    (h : Relation.EqvGen (fun u v => Relation.EqvGen (Conn ws listOne tsrc J) (true, u) (true, v) ∨
      CapBlockPair (ls.flatMap ws.word).length n u v)
      (capBlockIdx (ls.flatMap ws.word).length n i) (capBlockIdx (ls.flatMap ws.word).length n i')) :
    Conn ws listOne tsrc (capAtE e₀ a' ls rs J) (true, i) (true, i') := by
  set l := (ls.flatMap ws.word).length with hl
  set G : SymPlGH.Record.Direct.Expr := .tensor (idsE e₀ ls) (.tensor (.cap a') (idsE e₀ rs)) with hG
  have hcap : capAtE e₀ a' ls rs J = .comp J G := rfl
  rw [hcap, conn_comp_iff]
  -- a place of the target of the composite and its place below the block
  have hout : ∀ {k : ℕ}, k < l + (rs.flatMap ws.word).length →
      Relation.EqvGen (CompStep ws listOne tsrc J G) (2, k) (1, capBlockIdx l n k) := by
    intro k hk
    unfold capBlockIdx
    by_cases hkl : k < l
    · simp only [hkl, ↓reduceIte]
      have := eqvGen_tensor_left ws listOne tsrc (g := .tensor (.cap a') (idsE e₀ rs))
        (eqvGen_idsE ws listOne tsrc e₀ empty ls (i := k) hkl)
      exact Relation.EqvGen.symm _ _ (eqvGen_compSecond ws listOne tsrc (f := J) this)
    · simp only [hkl, ↓reduceIte]
      have h₁ := eqvGen_tensor_right ws listOne tsrc (f := .cap a')
        (eqvGen_idsE ws listOne tsrc e₀ empty rs (i := k - l) (by omega))
      simp only [shiftPlace_false, shiftPlace_true, srcLen, tgtLen, ha'] at h₁
      have h₂ := eqvGen_tensor_right ws listOne tsrc (f := idsE e₀ ls) h₁
      simp only [shiftPlace_false, shiftPlace_true, srcLen_idsE ws e₀ empty, tgtLen_idsE ws e₀ empty] at h₂
      have e := Relation.EqvGen.symm _ _ (eqvGen_compSecond ws listOne tsrc (f := J) h₂)
      simp only [compSecond_true, compSecond_false] at e
      rw [show k - l + 0 + l = k by omega, show k - l + 2 * n + l = k + 2 * n by omega] at e
      exact e
  -- the chain below, through the map and the cap
  have hmid : Relation.EqvGen (CompStep ws listOne tsrc J G) (1, capBlockIdx l n i) (1, capBlockIdx l n i') := by
    refine eqvGen_image (fun u => ((1 : ℕ), u)) (fun u v huv => ?_) h
    rcases huv with huv | ⟨hu₁, hu₂, rfl⟩
    · exact eqvGen_compFirst ws listOne tsrc (g := G) huv
    · have hc := conn_cap ws listOne tsrc (w := a') (i := u - l) (by omega)
      rw [ha'] at hc
      have h₁ := eqvGen_tensor_left ws listOne tsrc (g := idsE e₀ rs) (Relation.EqvGen.rel _ _ hc)
      have h₂ := eqvGen_tensor_right ws listOne tsrc (f := idsE e₀ ls) h₁
      simp only [shiftPlace_false, srcLen_idsE ws e₀ empty] at h₂
      have e := eqvGen_compSecond ws listOne tsrc (f := J) h₂
      simp only [compSecond_false] at e
      rw [show u - l + l = u by omega, show 2 * n - 1 - (u - l) + l = 2 * l + 2 * n - 1 - u by omega] at e
      exact e
  exact Relation.EqvGen.trans _ _ _ (hout hi) (Relation.EqvGen.trans _ _ _ hmid
    (Relation.EqvGen.symm _ _ (hout hi')))

end Expr

/-! ## The strands of a node between its slots -/

section Conn

variable {K : Type} (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (word : ℕ → Word)

/-- **A node of the fusion joins two slots**: its map joins their places at its target. -/
def NFConn (x : List (ℕ × Bool) × NFPay K) (a b : (ℕ × Bool) × ℕ) : Prop :=
  ∃ j j', (fuseRowSlots word x.1)[j]? = some a ∧ (fuseRowSlots word x.1)[j']? = some b ∧
    Relation.EqvGen (Expr.Conn ws listOne tsrc x.2.map) (true, j) (true, j')

variable {ws word}

/-- The port word has the length of the ribbon word. -/
theorem length_portWord (q : ℕ × Bool) : (portWord word q).length = (word q.1).length := by
  unfold portWord
  split_ifs <;> simp [length_dualWord]

/-- **The target of a map reading the words of a row has as many places as the row has slots.** -/
theorem tgtLen_eq_slots {pa : ℕ × Bool → ℕ} {row : List (ℕ × Bool)} {e : SymPlGH.Record.Direct.Expr}
    (htgt : e.tgt ws = (row.map pa).flatMap ws.word) (hw : ∀ q ∈ row, ws.word (pa q) = portWord word q) :
    Expr.tgtLen ws e = (fuseRowSlots word row).length := by
  rw [Expr.tgtLen_eq_length, htgt, length_fuseRowSlots, List.length_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  simp only [Function.comp_apply, hw q hq, length_portWord]

/-- The words at the addresses of a row have as many letters as the row has slots. -/
theorem length_flatMap_pa_eq_slots {pa : ℕ × Bool → ℕ} {row : List (ℕ × Bool)}
    (hw : ∀ q ∈ row, ws.word (pa q) = portWord word q) :
    ((row.map pa).flatMap ws.word).length = (fuseRowSlots word row).length := by
  rw [length_fuseRowSlots, List.length_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  simp only [Function.comp_apply, hw q hq, length_portWord]

end Conn

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  {word : ℕ → Word} {cross : List ℕ} {es : List ℕ} {S : ℕ × ℕ × ℕ → Prop}

/-- **A rotation of the first port to the end joins the slots the node joined** (Section 14), the transport continuing
its travelling argument. -/
theorem nfConn_rotPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) {p : ℕ × Bool} {rest : List (ℕ × Bool)}
    (hrow : ∀ q ∈ p :: rest, q.1 ∈ es) {pay : NFPay K} {V : (ℕ → List ℕ) → K}
    (h : T.NFRep X ws pa word S (p :: rest) pay V) {a b : (ℕ × Bool) × ℕ}
    (hc : NFConn ws listOne tsrc word (p :: rest, pay) a b) :
    NFConn ws listOne tsrc word (rest ++ [p], X.rotPay F ws pa p rest pay) a b := by
  obtain ⟨G, hN, hb, ha, -, -⟩ := h
  obtain ⟨j, j', hj, hj', hcj⟩ := hc
  have hp : p.1 ∈ es := hrow p List.mem_cons_self
  have hw : ∀ q ∈ p :: rest, ws.word (pa q) = portWord word q := fun q hq => pf.word q.1 (hrow q hq) q.2
  have hx : pa (p.1, !p.2) ∈ cross := pf.cross p.1 hp (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  have hcb := X.factorOK_crossF hb oldX basedX
  have hca := X.factorOK_crossF ha oldX basedX
  have hT := (X.ndn_pairTransE fits hx hb ha).1
  have hlenJ := tgtLen_eq_slots (ws := ws) hN.1.2.1 hw
  have hjl : j < Expr.tgtLen ws pay.map := by
    rw [hlenJ]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hjl' : j' < Expr.tgtLen ws pay.map := by
    rw [hlenJ]; exact (List.getElem?_eq_some_iff.mp hj').1
  have hn : (ws.word (pa p)).length = (word p.1).length := by
    rw [hw p List.mem_cons_self, length_portWord]
  have hn' : (ws.word (pa (p.1, !p.2))).length = (word p.1).length := by
    rw [pf.word p.1 hp (!p.2), length_portWord]
  have hus : ((X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb) ++
      X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)).flatMap ws.word).length =
      (X.vacW (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb)).length +
        (X.vacW (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)).length := by
    rw [List.flatMap_append, X.vacAddrs_words fits hcb, X.vacAddrs_words fits hca, List.length_append]
  have hrs : ((rest.map pa).flatMap ws.word).length = (fuseRowSlots word rest).length :=
    length_flatMap_pa_eq_slots fun q hq => hw q (List.mem_cons_of_mem _ hq)
  have hc := Expr.conn_rotPastE ws listOne tsrc fits.empty hn hn'
    (us := X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb) ++
      X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)) (rs := rest.map pa)
    (T := X.pairTransE F ws (pa (p.1, !p.2)) pay.fb pay.fa) (J := pay.map)
    (by rw [Expr.srcLen_eq_length, hT.1, hus]; simp only [List.length_append]; omega)
    (by rw [Expr.tgtLen_eq_length, hT.2.1, Expr.srcLen_eq_length, hN.1.1]; simp only [List.length_append]; omega)
    (by rw [Expr.tgtLen_eq_length, hN.1.2.1]; simp only [List.map_cons, List.flatMap_cons, List.length_append, hn])
    (fun k hk => by
      rw [hus]
      exact X.eqvGen_conn_pairTransE listOne tsrc fits htr hx hb ha (by rw [hn']; exact hk))
    hjl hjl' hcj
  rw [hrs] at hc
  have hj₀ : j < (fuseRowSlots word (p :: rest)).length := (List.getElem?_eq_some_iff.mp hj).1
  have hj₀' : j' < (fuseRowSlots word (p :: rest)).length := (List.getElem?_eq_some_iff.mp hj').1
  exact ⟨_, _, (getElem?_fuseRowSlots_rot word p rest hj₀).trans hj,
    (getElem?_fuseRowSlots_rot word p rest hj₀').trans hj', Relation.EqvGen.rel _ _ hc⟩

/-- **Rotations join the slots the node joined.** -/
theorem nfConn_rotKNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) {V : (ℕ → List ℕ) → K} :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), (∀ q ∈ x.1, q.1 ∈ es) → T.NFRep X ws pa word S x.1 x.2 V →
      ∀ {a b : (ℕ × Bool) × ℕ}, NFConn ws listOne tsrc word x a b →
        NFConn ws listOne tsrc word (X.rotKNF F ws pa k x) a b
  | 0, _, _, _, _, _, hc => hc
  | _ + 1, ([], _), _, _, _, _, hc => hc
  | k + 1, (p :: row, pay), hrow, h, a, b, hc => by
    rw [rotKNF]
    refine nfConn_rotKNF fits pf htr k _ (fun q hq => hrow q ?_) (NFRep.rot X fits pf hrow h)
      (X.nfConn_rotPay listOne tsrc fits pf htr hrow h hc)
    simp only [List.mem_append, List.mem_cons] at hq ⊢
    tauto

/-- **The juxtaposition of two nodes joins the slots the first node joined.** -/
theorem nfConn_tensorPay_left {r₁ r₂ : List (ℕ × Bool)} {pay₁ pay₂ : NFPay K} {a b : (ℕ × Bool) × ℕ}
    (hc : NFConn ws listOne tsrc word (r₁, pay₁) a b) :
    NFConn ws listOne tsrc word (r₁ ++ r₂, X.tensorPay F ws pay₁ pay₂) a b := by
  obtain ⟨j, j', hj, hj', hcj⟩ := hc
  refine ⟨j, j', ?_, ?_, Relation.EqvGen.rel _ _
    (Expr.conn_comp_of_second ws listOne tsrc (Expr.eqvGen_tensor_left ws listOne tsrc hcj))⟩
  · rw [fuseRowSlots_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  · rw [fuseRowSlots_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj').1]
    exact hj'

/-- **The juxtaposition of two nodes joins the slots the second node joined.** -/
theorem nfConn_tensorPay_right (pf : PortsFit ws cross pa word es) {r₁ r₂ : List (ℕ × Bool)}
    (hr₁ : ∀ q ∈ r₁, q.1 ∈ es) {pay₁ pay₂ : NFPay K} (htgt₁ : pay₁.map.tgt ws = (r₁.map pa).flatMap ws.word)
    {a b : (ℕ × Bool) × ℕ} (hc : NFConn ws listOne tsrc word (r₂, pay₂) a b) :
    NFConn ws listOne tsrc word (r₁ ++ r₂, X.tensorPay F ws pay₁ pay₂) a b := by
  obtain ⟨j, j', hj, hj', hcj⟩ := hc
  have hl := tgtLen_eq_slots (word := word) htgt₁ fun q hq => pf.word q.1 (hr₁ q hq) q.2
  have h₁ := Expr.eqvGen_tensor_right ws listOne tsrc (f := pay₁.map) hcj
  simp only [Expr.shiftPlace_true, hl] at h₁
  refine ⟨j + (fuseRowSlots word r₁).length, j' + (fuseRowSlots word r₁).length, ?_, ?_,
    Relation.EqvGen.rel _ _ (Expr.conn_comp_of_second ws listOne tsrc h₁)⟩
  · rw [fuseRowSlots_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
    exact hj
  · rw [fuseRowSlots_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
    exact hj'

/-- **The cap of the two ends of a ribbon at adjacent ports joins the slots off the ribbon joined through the node and
the ribbon** (Section 14): a letter of the ribbon read at one port is joined by the cap to the same letter read at the
other port. -/
theorem nfConn_capNFPay (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es) {L R : List (ℕ × Bool)}
    {q : ℕ × Bool} (hrow : ∀ r ∈ L ++ q :: (q.1, !q.2) :: R, r.1 ∈ es) (nd : (L ++ q :: (q.1, !q.2) :: R).Nodup)
    {pay : NFPay K} {a b : (ℕ × Bool) × ℕ} (ha : a ∈ fuseRowSlots word (L ++ R)) (hb : b ∈ fuseRowSlots word (L ++ R))
    (hc : Relation.EqvGen (fun c d => NFConn ws listOne tsrc word (L ++ q :: (q.1, !q.2) :: R, pay) c d ∨
      RibbonEdge word q.1 c d) a b) :
    NFConn ws listOne tsrc word (L ++ R, capNFPay F pa (q.1, !q.2) L R pay) a b := by
  set S := fuseRowSlots word (L ++ q :: (q.1, !q.2) :: R) with hS
  set S' := fuseRowSlots word (L ++ R) with hS'
  set l := (fuseRowSlots word L).length with hl
  set n := (word q.1).length with hn
  have hSnd : S.Nodup := nodup_fuseRowSlots word nd
  have hSe : S = fuseRowSlots word L ++ (fuseSlots word q ++ (fuseSlots word (q.1, !q.2) ++ fuseRowSlots word R)) := by
    rw [hS, fuseRowSlots_append, fuseRowSlots_cons, fuseRowSlots_cons]
  have hS'e : S' = fuseRowSlots word L ++ fuseRowSlots word R := by rw [hS', fuseRowSlots_append]
  have hq₁ : (fuseSlots word q).length = n := length_fuseSlots word q
  have hq₂ : (fuseSlots word (q.1, !q.2)).length = n := length_fuseSlots word _
  -- the position in the row of a slot off the ribbon
  have hpos : ∀ {c : (ℕ × Bool) × ℕ}, c ∈ S' → S.idxOf c = capBlockIdx l n (S'.idxOf c) := by
    intro c hcS
    have hS'nd : S'.Nodup := nodup_fuseRowSlots word (by
      have := nd
      rw [List.nodup_append, List.nodup_cons, List.nodup_cons] at this
      exact List.nodup_append.mpr ⟨this.1, this.2.1.2.2, fun x hx y hy => this.2.2 x hx y
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))⟩)
    obtain ⟨k, hk, hck⟩ := List.getElem_of_mem hcS
    have hk' : S'[k]? = some c := List.getElem?_eq_some_iff.mpr ⟨hk, hck⟩
    rw [idxOf_eq_of_getElem? hS'nd hk']
    unfold capBlockIdx
    by_cases hkl : k < l
    · simp only [hkl, ↓reduceIte]
      refine idxOf_eq_of_getElem? hSnd ?_
      rw [hS'e, List.getElem?_append_left hkl] at hk'
      rw [hSe, List.getElem?_append_left hkl]
      exact hk'
    · simp only [hkl, ↓reduceIte]
      refine idxOf_eq_of_getElem? hSnd ?_
      rw [hS'e, List.getElem?_append_right (by omega)] at hk'
      rw [hSe, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      rw [show k + 2 * n - l - (fuseSlots word q).length - (fuseSlots word (q.1, !q.2)).length = k - l by omega]
      exact hk'
  -- the chain in the positions of the row
  have hchain : Relation.EqvGen (fun u v => Relation.EqvGen (Expr.Conn ws listOne tsrc pay.map) (true, u) (true, v) ∨
      CapBlockPair l n u v) (S.idxOf a) (S.idxOf b) := by
    refine eqvGen_image S.idxOf (fun c d hcd => ?_) hc
    rcases hcd with ⟨j, j', hj, hj', hcj⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩
    · rw [idxOf_eq_of_getElem? hSnd hj, idxOf_eq_of_getElem? hSnd hj']
      exact Relation.EqvGen.rel _ _ (Or.inl hcj)
    · obtain ⟨⟨e, β⟩, k⟩ := c
      obtain ⟨⟨e', β'⟩, k'⟩ := d
      simp only at h₁ h₂ h₃ h₄ h₅
      subst h₁ h₂ h₃ h₅
      refine Relation.EqvGen.rel _ _ (Or.inr ?_)
      by_cases hβ : β = q.2
      · subst hβ
        have hc₁ : S[l + k]? = some ((q.1, q.2), k) := by
          rw [hSe, List.getElem?_append_right (by omega), show l + k - l = k by omega,
            List.getElem?_append_left (by omega)]
          exact getElem?_fuseSlots h₄
        have hc₂ : S[l + n + (n - 1 - k)]? = some ((q.1, !q.2), n - 1 - k) := by
          rw [hSe, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega), show l + n + (n - 1 - k) - l - (fuseSlots word q).length =
              n - 1 - k by omega]
          exact getElem?_fuseSlots (by simp only; omega)
        rw [idxOf_eq_of_getElem? hSnd hc₁, idxOf_eq_of_getElem? hSnd hc₂]
        exact ⟨by omega, by omega, by omega⟩
      · have hβ' : β = !q.2 := by cases β <;> cases h : q.2 <;> simp_all
        subst hβ'
        have hc₁ : S[l + n + k]? = some ((q.1, !q.2), k) := by
          rw [hSe, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega), show l + n + k - l - (fuseSlots word q).length = k by omega]
          exact getElem?_fuseSlots h₄
        have hc₂ : S[l + (n - 1 - k)]? = some ((q.1, !!q.2), n - 1 - k) := by
          rw [hSe, List.getElem?_append_right (by omega), show l + (n - 1 - k) - l = n - 1 - k by omega,
            List.getElem?_append_left (by omega), Bool.not_not]
          exact getElem?_fuseSlots (by omega)
        rw [idxOf_eq_of_getElem? hSnd hc₁, idxOf_eq_of_getElem? hSnd hc₂]
        exact ⟨by omega, by omega, by omega⟩
  rw [hpos ha, hpos hb] at hchain
  have hw : ∀ r ∈ L ++ q :: (q.1, !q.2) :: R, ws.word (pa r) = portWord word r :=
    fun r hr => pf.word r.1 (hrow r hr) r.2
  have hls : ((L.map pa).flatMap ws.word).length = l :=
    length_flatMap_pa_eq_slots fun r hr => hw r (List.mem_append_left _ hr)
  have hrs : ((R.map pa).flatMap ws.word).length = (fuseRowSlots word R).length :=
    length_flatMap_pa_eq_slots fun r hr => hw r (by simp [hr])
  have ha' : (ws.word (pa (q.1, !q.2))).length = n := by
    rw [hw _ (by simp), length_portWord]
  have hlen' : S'.length = l + (fuseRowSlots word R).length := by rw [hS'e, List.length_append]
  have hia := List.idxOf_lt_length_of_mem ha
  have hib := List.idxOf_lt_length_of_mem hb
  have hconn := Expr.conn_capAtE ws listOne tsrc (J := pay.map) (ls := L.map pa) (rs := R.map pa)
    (a' := pa (q.1, !q.2)) fits.empty ha' (i := S'.idxOf a) (i' := S'.idxOf b)
    (by rw [hls, hrs]; omega) (by rw [hls, hrs]; omega) (by rw [hls]; exact hchain)
  exact ⟨S'.idxOf a, S'.idxOf b, List.getElem?_idxOf ha, List.getElem?_idxOf hb, Relation.EqvGen.rel _ _ hconn⟩

/-- **The fusion of two nodes along a ribbon joins the slots off the ribbon that the two nodes and the ribbon join**
(Section 14). -/
theorem nfConn_fuseNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K}
    (hp : p ∈ x.1) (hq : Direct.mate p ∈ y.1) (hx : ∀ q ∈ x.1, q.1 ∈ es) (hy : ∀ q ∈ y.1, q.1 ∈ es)
    (nd : (y.1 ++ x.1).Nodup) {Vx Vy : (ℕ → List ℕ) → K} (rx : T.NFRep X ws pa word S x.1 x.2 Vx)
    (ry : T.NFRep X ws pa word S y.1 y.2 Vy) {a b : (ℕ × Bool) × ℕ}
    (ha : a ∈ fuseRowSlots word (X.fuseNF F ws pa p x y).1) (hb : b ∈ fuseRowSlots word (X.fuseNF F ws pa p x y).1)
    (hc : Relation.EqvGen (fun c d => NFConn ws listOne tsrc word x c d ∨ NFConn ws listOne tsrc word y c d ∨
      RibbonEdge word p.1 c d) a b) :
    NFConn ws listOne tsrc word (X.fuseNF F ws pa p x y) a b := by
  have rx' := NFRep.rotK fits pf (x.1.idxOf p) x hx rx
  have ry' := NFRep.rotK fits pf (y.1.idxOf (Direct.mate p) + 1) y hy ry
  have ex : (X.rotKNF F ws pa (x.1.idxOf p) x).1 = p :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail := by
    rw [rotKNF_fst, rotate_idxOf hp, List.tail_cons]
  have ey : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1 =
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++ [Direct.mate p] := by
    have hlt := List.idxOf_lt_length_of_mem hq
    rw [rotKNF_fst, List.rotate_eq_drop_append_take (by omega), List.take_add_one,
      List.getElem?_eq_getElem hlt, List.getElem_idxOf]
    simp [List.dropLast_append_of_ne_nil]
  have hrx : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1, q.1 ∈ es := by
    rw [rotKNF_fst]; exact fun q hq' => hx q ((List.rotate_perm _ _).subset hq')
  have hry : ∀ q ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1, q.1 ∈ es := by
    rw [rotKNF_fst]; exact fun q hq' => hy q ((List.rotate_perm _ _).subset hq')
  have row : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1 ++ (X.rotKNF F ws pa (x.1.idxOf p) x).1 =
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
        ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) ::
          (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail) := by
    conv_lhs => rw [ey, ex]
    simp [Direct.mate]
  have hrow : ∀ r ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
      ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail),
      r.1 ∈ es := by
    intro r hr
    rw [← row] at hr
    rcases List.mem_append.mp hr with h | h
    · exact hry r h
    · exact hrx r h
  have ndrow : ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
      ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) ::
        (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail)).Nodup := by
    rw [← row, rotKNF_fst, rotKNF_fst]
    exact (((List.rotate_perm _ _).append (List.rotate_perm _ _))).nodup_iff.mpr nd
  have htgtY : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).2.map.tgt ws =
      ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.map pa).flatMap ws.word := by
    obtain ⟨G, hN, -⟩ := ry'
    exact hN.1.2.1
  have hT : ∀ c d, (NFConn ws listOne tsrc word x c d ∨ NFConn ws listOne tsrc word y c d ∨
      RibbonEdge word p.1 c d) →
      NFConn ws listOne tsrc word ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
        ((Direct.mate p) :: ((Direct.mate p).1, !(Direct.mate p).2) :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail),
        X.tensorPay F ws (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).2
          (X.rotKNF F ws pa (x.1.idxOf p) x).2) c d ∨ RibbonEdge word (Direct.mate p).1 c d := by
    rintro c d (h | h | h)
    · left
      rw [← row]
      exact X.nfConn_tensorPay_right listOne tsrc pf hry htgtY
        (X.nfConn_rotKNF listOne tsrc fits pf htr _ x hx rx h)
    · left
      rw [← row]
      exact X.nfConn_tensorPay_left listOne tsrc (X.nfConn_rotKNF listOne tsrc fits pf htr _ y hy ry h)
    · exact Or.inr h
  have hres := X.nfConn_capNFPay listOne tsrc fits pf hrow ndrow ha hb
    (eqvGen_image id (fun c d h => Relation.EqvGen.rel _ _ (hT c d h)) hc)
  have e2 : ((Direct.mate p).1, !(Direct.mate p).2) = p := by simp
  rw [e2] at hres
  exact hres

/-- **The cap of a ribbon with adjacent ends at one node joins the slots off the ribbon that the node and the ribbon
join** (Section 14). -/
theorem nfConn_capLoopNF (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) {p : ℕ × Bool} {x : List (ℕ × Bool) × NFPay K}
    {rest : List (ℕ × Bool)} (hR : x.1.rotate (x.1.idxOf p) = p :: Direct.mate p :: rest)
    (hx : ∀ q ∈ x.1, q.1 ∈ es) (nd : x.1.Nodup) {V : (ℕ → List ℕ) → K} (rx : T.NFRep X ws pa word S x.1 x.2 V)
    {a b : (ℕ × Bool) × ℕ} (ha : a ∈ fuseRowSlots word (X.capLoopNF F ws pa p x).1)
    (hb : b ∈ fuseRowSlots word (X.capLoopNF F ws pa p x).1)
    (hc : Relation.EqvGen (fun c d => NFConn ws listOne tsrc word x c d ∨ RibbonEdge word p.1 c d) a b) :
    NFConn ws listOne tsrc word (X.capLoopNF F ws pa p x) a b := by
  have ex : (X.rotKNF F ws pa (x.1.idxOf p) x).1 = [] ++ p :: (p.1, !p.2) :: rest := by
    rw [rotKNF_fst, hR, List.nil_append]
  have hrx : ∀ r ∈ [] ++ p :: (p.1, !p.2) :: rest, r.1 ∈ es := by
    rw [← ex, rotKNF_fst]; exact fun q hq' => hx q ((List.rotate_perm _ _).subset hq')
  have ndrow : ([] ++ p :: (p.1, !p.2) :: rest).Nodup := by
    rw [← ex, rotKNF_fst]
    exact (List.rotate_perm _ _).nodup_iff.mpr nd
  have e1 : (X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2 = rest := by rw [ex]; rfl
  have hT : ∀ c d, (NFConn ws listOne tsrc word x c d ∨ RibbonEdge word p.1 c d) →
      NFConn ws listOne tsrc word ([] ++ p :: (p.1, !p.2) :: rest, (X.rotKNF F ws pa (x.1.idxOf p) x).2) c d ∨
        RibbonEdge word p.1 c d := by
    rintro c d (h | h)
    · left
      rw [← ex]
      exact X.nfConn_rotKNF listOne tsrc fits pf htr _ x hx rx h
    · exact Or.inr h
  have ha' : a ∈ fuseRowSlots word ([] ++ rest) := by
    simp only [FoldedExtraction.capLoopNF, e1] at ha
    simpa using ha
  have hb' : b ∈ fuseRowSlots word ([] ++ rest) := by
    simp only [FoldedExtraction.capLoopNF, e1] at hb
    simpa using hb
  have hres := X.nfConn_capNFPay listOne tsrc fits pf hrx ndrow ha' hb'
    (eqvGen_image id (fun c d h => Relation.EqvGen.rel _ _ (hT c d h)) hc)
  simp only [FoldedExtraction.capLoopNF, e1]
  simpa using hres

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
