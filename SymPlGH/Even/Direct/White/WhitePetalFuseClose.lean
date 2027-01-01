module

public import SymPlGH.Even.Direct.White.WhitePetalFuseNet
public import SymPlGH.Even.Direct.White.WhitePetalFuseRowsPlanar

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fused disk

Section 14: the greedy elimination of a plane disk whose boundary ports `Bd` lie
in one piece removes every internal ribbon in as many steps as there are internal ribbons
(`ReplayTable.FuseNet.eliminateAll`): a fusion or a cap removes one ribbon and keeps the rows plane and the boundary
ports in one piece, and while an internal ribbon remains one of them applies (`PlanarRows.rowProgress`). The ports left,
read from the first boundary port, are the boundary ports in order (`ReplayTable.FuseNet.finalRow`). The remaining
nodes, juxtaposed (`ReplayTable.FoldedExtraction.closeNF`), form one node in the normal form whose row is a reordering of
the boundary ports and which represents the value of the disk (`ReplayTable.FuseNet.close`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) (F : FuseAddrs)
  (ws : WordProgram)

/-- **The juxtaposition of the remaining nodes**: the rows concatenated and the payloads juxtaposed; no node is the
identity of the empty word. -/
def closeNF : List (List (ℕ × Bool) × NFPay K) → List (ℕ × Bool) × NFPay K
  | [] => ([],⟨.identity F.e₀,none,none,1⟩)
  | x :: xs => (x.1 ++ (closeNF xs).1,X.tensorPay F ws x.2 (closeNF xs).2)

/-- The row of closing nodes is the concatenation of their rows. -/
theorem closeNF_fst : ∀ nodes : List (List (ℕ × Bool) × NFPay K),
    (X.closeNF F ws nodes).1 = nodes.flatMap Prod.fst
  | [] => rfl
  | x :: xs => by
    rw [closeNF,List.flatMap_cons,closeNF_fst xs]

variable {X F ws} {pa : ℕ × Bool → ℕ}

/-- The identity of the empty word represents the constant one. -/
theorem NFRep.unit {cross : List ℕ} (fits : T.FuseFits X F ws cross) (word : ℕ → Word) {S : ℕ × ℕ × ℕ → Prop} :
    T.NFRep X ws pa word S [] ⟨.identity F.e₀,none,none,1⟩ (fun _ => 1) := by
  refine ⟨_,(Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := T.strandPasses) F.e₀).cast
    (by simp [vacW,fits.empty]) (by simp [fits.empty]),T.factorOK_none true,T.factorOK_none false,fun col _ => ?_,
    triplesIn_identity _⟩
  simp [fedState,sumOver,vlistS,vacW,vacS]

/-- **The juxtaposition of nodes represents the product** of their functions. -/
theorem NFRep.closeNF {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop}
    {es : List ℕ} (pf : PortsFit ws cross pa word es) :
    ∀ A : List (List (ℕ × Bool) × (NFPay K × ((ℕ → List ℕ) → K))),
      (∀ a ∈ A, T.NFRep X ws pa word S a.1 a.2.1 a.2.2) → (∀ a ∈ A, ∀ q ∈ a.1, q.1 ∈ es) →
      T.NFRep X ws pa word S (X.closeNF F ws (A.map (mapSnd Prod.fst))).1 (X.closeNF F ws (A.map (mapSnd Prod.fst))).2
        (fun col => (A.map fun a => a.2.2 col).prod)
  | [], _, _ => by
    simpa [FoldedExtraction.closeNF] using NFRep.unit (pa := pa) (S := S) fits word
  | a :: A, rep, inEs => by
    have r := NFRep.tensor X fits pf (inEs a List.mem_cons_self) (rep a List.mem_cons_self)
      (NFRep.closeNF fits pf A (fun b hb => rep b (List.mem_cons_of_mem _ hb))
        (fun b hb => inEs b (List.mem_cons_of_mem _ hb)))
    simpa [FoldedExtraction.closeNF] using r

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ}

/-- The port of a fusion lies on a remaining ribbon. -/
theorem FuseNet.fuse_ribbon {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) {p : ℕ × Bool}
    {x y : List (ℕ × Bool) × NFPay K} {rest : List (List (ℕ × Bool) × NFPay K)}
    (hs : fuseSplit nodes = some (p,x,y,rest)) : p.1 ∈ Rs := by
  obtain ⟨perm,hp,hq⟩ := fuseSplit_spec hs
  exact h.ribbon (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩)
    (List.mem_flatMap.mpr ⟨y,perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self),hq⟩)

/-- The port of a cap lies on a remaining ribbon. -/
theorem FuseNet.cap_ribbon {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) {p : ℕ × Bool}
    {x : List (ℕ × Bool) × NFPay K} {rest : List (List (ℕ × Bool) × NFPay K)}
    (hs : capSplit nodes = some (p,x,rest)) : p.1 ∈ Rs := by
  obtain ⟨perm,hp,adj⟩ := capSplit_spec hs
  obtain ⟨R,hR⟩ := rotate_of_adjacentIn hp adj
  have hq : Direct.mate p ∈ x.1 := (List.rotate_perm x.1 (x.1.idxOf p)).subset (by rw [hR]; simp)
  exact h.ribbon (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩)
    (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hq⟩)

/-- The ports of the nodes and the other ends of the boundary ports are distinct. -/
theorem FuseNet.nodup_outer {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) :
    (nodes.flatMap Prod.fst ++ (Bd.map Direct.mate).reverse).Nodup := by
  have bdNd : Bd.Nodup := List.Nodup.of_map Prod.fst h.bdNodup
  refine List.nodup_append.mpr ⟨h.nodup_ports,?_,fun a ha c hc e => ?_⟩
  · refine List.nodup_reverse.mpr (List.Nodup.map (fun u v e => ?_) bdNd)
    rw [← mate_mate_port u,e,mate_mate_port]
  · subst e
    simp only [List.mem_reverse,List.mem_map] at hc
    obtain ⟨b,hb,rfl⟩ := hc
    rcases List.mem_append.mp (h.ports.subset ha) with h1 | h1
    · exact h.bd_out b hb (mem_bothEnds.mp h1 : (Direct.mate b).1 ∈ Rs)
    · have hne : Direct.mate b ≠ b := by obtain ⟨e,bb⟩ := b; cases bb <;> simp [Direct.mate]
      exact hne (List.inj_on_of_nodup_map h.bdNodup h1 hb rfl)

/-- A port of the nodes off the boundary lies on a remaining ribbon, with its other end. -/
theorem FuseNet.closed_off {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) :
    ∀ q ∈ nodes.flatMap Prod.fst, q ∉ Bd → Direct.mate q ∈ nodes.flatMap Prod.fst := by
  intro q hq hqB
  rcases List.mem_append.mp (h.ports.subset hq) with h1 | h1
  · have h2 : q.1 ∈ Rs := mem_bothEnds.mp h1
    exact h.ports.symm.subset (List.mem_append_left _ ((mem_bothEnds (p := Direct.mate q)).mpr h2))
  · exact absurd h1 hqB

/-- **The fusion of a plane disk whose boundary ports lie in one piece removes every internal
ribbon** (for Lemma 14.13), and keeps the rows plane and the boundary ports in one piece. -/
theorem FuseNet.eliminateAll {cross : List ℕ} (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)) (Rs : List ℕ), Rs.length = k →
      T.FuseNet X ws pa word S es nodes Rs Bd Z → PlanarRows (nodes.map Prod.fst ++ [(Bd.map Direct.mate).reverse]) →
      RowsJoined (nodes.map Prod.fst) Bd →
      T.FuseNet X ws pa word S es (X.eliminateNF F ws pa k nodes) [] Bd Z ∧
        PlanarRows ((X.eliminateNF F ws pa k nodes).map Prod.fst ++ [(Bd.map Direct.mate).reverse]) ∧
        RowsJoined ((X.eliminateNF F ws pa k nodes).map Prod.fst) Bd
  | 0, nodes, Rs, hk, h, plane, j => by
    rw [List.length_eq_zero_iff] at hk
    subst hk
    exact ⟨h,plane,j⟩
  | k + 1, nodes, Rs, hk, h, plane, j => by
    show T.FuseNet X ws pa word S es (X.eliminateNF F ws pa k (X.elimStepNF F ws pa nodes)) [] Bd Z ∧
      PlanarRows ((X.eliminateNF F ws pa k (X.elimStepNF F ws pa nodes)).map Prod.fst ++
        [(Bd.map Direct.mate).reverse]) ∧
      RowsJoined ((X.eliminateNF F ws pa k (X.elimStepNF F ws pa nodes)).map Prod.fst) Bd
    have outRs : ∀ p : ℕ × Bool, p.1 ∈ Rs → ∀ q ∈ Bd, q ≠ p ∧ q ≠ Direct.mate p := fun p hp q hq =>
      ⟨fun e => h.bd_out q hq (e ▸ hp),fun e => h.bd_out q hq (by rw [e]; exact hp)⟩
    unfold FoldedExtraction.elimStepNF
    cases hf : fuseSplit nodes with
    | some q =>
      obtain ⟨p,x,y,rest⟩ := q
      have eRs := h.fuse_ribbon hf
      obtain ⟨_,hp,hq⟩ := fuseSplit_spec hf
      refine FuseNet.eliminateAll fits pf k _ (Rs.erase p.1) ?_ (h.fuse fits pf hf) ?_ ?_
      · rw [List.length_erase_of_mem eRs,hk]; rfl
      · rw [List.map_cons,FoldedExtraction.fuseNF_fst hp hq,List.cons_append]
        exact plane.fuse_open hf
      · rw [List.map_cons,FoldedExtraction.fuseNF_fst hp hq]
        exact RowsJoined.fuse h.nodup_ports hf (outRs p eRs) j
    | none =>
      cases hc : capSplit nodes with
      | some q =>
        obtain ⟨p,x,rest⟩ := q
        have eRs := h.cap_ribbon hc
        obtain ⟨_,hp,adj⟩ := capSplit_spec hc
        obtain ⟨R,hR⟩ := rotate_of_adjacentIn hp adj
        have fst : (X.capLoopNF F ws pa p x).1 = R := by
          simp [FoldedExtraction.capLoopNF,FoldedExtraction.rotKNF_fst,hR]
        refine FuseNet.eliminateAll fits pf k _ (Rs.erase p.1) ?_ (h.cap fits pf hc) ?_ ?_
        · rw [List.length_erase_of_mem eRs,hk]; rfl
        · rw [List.map_cons,fst,List.cons_append]
          exact plane.cap_open hc hR
        · rw [List.map_cons,fst]
          exact RowsJoined.cap h.nodup_ports hc hR (outRs p eRs) j
      | none =>
        exfalso
        have rot := PlanarRows.rowProgress plane h.nodup_outer h.closed_off (List.Nodup.of_map Prod.fst h.bdNodup)
          j hf hc
        obtain ⟨e,rest,rfl⟩ : ∃ e rest, Rs = e :: rest := by
          cases Rs with
          | nil => simp at hk
          | cons e rest => exact ⟨e,rest,rfl⟩
        have h1 : (e,false) ∈ nodes.flatMap Prod.fst :=
          h.ports.symm.subset (List.mem_append_left _ (by simp [bothEnds]))
        have h2 : (e,false) ∈ Bd := by rw [← rot]; exact List.mem_rotate.mpr h1
        exact h.bd_out _ h2 List.mem_cons_self

/-- **The ports left by the fusion read the boundary in order** (for Lemma 14.13): with no internal
ribbon left, the ports of
the nodes, read from the first boundary port, are the boundary ports in order. -/
theorem FuseNet.finalRow {nodes : List (List (ℕ × Bool) × NFPay K)} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes [] Bd Z)
    (plane : PlanarRows (nodes.map Prod.fst ++ [(Bd.map Direct.mate).reverse])) (j : RowsJoined (nodes.map Prod.fst) Bd) :
    (nodes.flatMap Prod.fst).rotate ((nodes.flatMap Prod.fst).idxOf (Bd.headD (0,false))) = Bd := by
  have hf : fuseSplit nodes = none := by
    cases hs : fuseSplit nodes with
    | none => rfl
    | some q =>
      obtain ⟨p,x,y,rest⟩ := q
      exact absurd (h.fuse_ribbon hs) (by simp)
  have hc : capSplit nodes = none := by
    cases hs : capSplit nodes with
    | none => rfl
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      exact absurd (h.cap_ribbon hs) (by simp)
  exact PlanarRows.rowProgress plane h.nodup_outer h.closed_off (List.Nodup.of_map Prod.fst h.bdNodup) j hf hc

/-- **The fused disk** (for Lemma 14.13): with no internal ribbon left, the juxtaposition of the
nodes is one node in the
normal form whose row is a reordering of the boundary ports and which represents the value. -/
theorem FuseNet.close {cross : List ℕ} (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {nodes : List (List (ℕ × Bool) × NFPay K)} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes [] Bd Z) :
    (X.closeNF F ws nodes).1.Perm Bd ∧ ∃ V, T.NFRep X ws pa word S (X.closeNF F ws nodes).1 (X.closeNF F ws nodes).2 V ∧
      ∀ col, Z col = V col := by
  refine ⟨?_,?_⟩
  · rw [FoldedExtraction.closeNF_fst]
    simpa [bothEnds] using h.ports
  · obtain ⟨A,hA,repA,hZ⟩ := h.value
    subst hA
    refine ⟨_,FoldedExtraction.NFRep.closeNF fits pf A (fun a ha => (repA a ha).1) (fun a ha q hq => ?_),
      fun col => ?_⟩
    · exact h.inEs q (List.mem_flatMap.mpr ⟨mapSnd Prod.fst a,List.mem_map_of_mem ha,hq⟩)
    · rw [hZ col]
      rfl

end ReplayTable

end SymPlGH.Record.Direct
