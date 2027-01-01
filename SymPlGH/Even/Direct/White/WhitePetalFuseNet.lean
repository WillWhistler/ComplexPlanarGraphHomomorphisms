module

public import SymPlGH.Even.Direct.White.WhitePetalFuseSteps
public import SymPlGH.Even.Direct.Compile.CompileNetwork

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of a disk along its fusion

Lemma 14.34. During the fusion of a disk the value
of the disk is the contraction of the current nodes over the remaining internal ribbons (`ReplayTable.FuseNet`): every
remaining ribbon has its two ends among the ports of the nodes, the other ports are the boundary ports of the disk, one
per boundary ribbon; every node represents, in the normal form, a function of the assignments that reads only the
ribbons of its row; the value is the sum over the remaining ribbons of the product of these functions. A fusion or a cap
of the ribbon `e` sums `e` into the new node (`ReplayTable.FuseNet.step`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction) (F : FuseAddrs)
  (ws : WordProgram) (pa : ℕ × Bool → ℕ) (word : ℕ → Word) (S : ℕ × ℕ × ℕ → Prop) (es : List ℕ)

/-- **The state of the fusion of a disk**: the remaining internal ribbons `Rs` are distinct and their two ends and the
boundary ports `Bd` (one per boundary ribbon, none internal) are the ports of the nodes; the ports lie on the ribbons
`es`; every node represents in the normal form a function reading only its row; and the value `Z` is the contraction of
these functions over the remaining ribbons. -/
structure FuseNet (nodes : List (List (ℕ × Bool) × NFPay K)) (Rs : List ℕ) (Bd : List (ℕ × Bool))
    (Z : (ℕ → List ℕ) → K) : Prop where
  nodup : Rs.Nodup
  ports : (nodes.flatMap Prod.fst).Perm (bothEnds Rs ++ Bd)
  bd_out : ∀ q ∈ Bd, q.1 ∉ Rs
  bdNodup : (Bd.map Prod.fst).Nodup
  inEs : ∀ q ∈ nodes.flatMap Prod.fst, q.1 ∈ es
  value : ∃ A : List (List (ℕ × Bool) × (NFPay K × ((ℕ → List ℕ) → K))),
    A.map (mapSnd Prod.fst) = nodes ∧
    (∀ a ∈ A, T.NFRep X ws pa word S a.1 a.2.1 a.2.2 ∧ Local a.1 a.2.2) ∧
    ∀ col, Z col = sumCol T.alphabet.dim word Rs (fun c => (A.map fun a => a.2.2 c).prod) col

variable {T X F ws pa word S es}

/-- The ports of the nodes are distinct. -/
theorem FuseNet.nodup_ports {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) : (nodes.flatMap Prod.fst).Nodup := by
  refine h.ports.nodup_iff.mpr (List.nodup_append.mpr ⟨nodup_bothEnds h.nodup,?_,?_⟩)
  · exact List.Nodup.of_map Prod.fst h.bdNodup
  · intro a ha b hb e
    subst e
    exact h.bd_out a hb (mem_bothEnds.mp ha)

/-- A port whose other end is also a port lies on a remaining ribbon. -/
theorem FuseNet.ribbon {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ} {Bd : List (ℕ × Bool)}
    {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) {p : ℕ × Bool}
    (hp : p ∈ nodes.flatMap Prod.fst) (hq : Direct.mate p ∈ nodes.flatMap Prod.fst) : p.1 ∈ Rs := by
  rcases List.mem_append.mp (h.ports.subset hp) with h1 | h1
  · exact mem_bothEnds.mp h1
  · rcases List.mem_append.mp (h.ports.subset hq) with h2 | h2
    · exact (mem_bothEnds.mp h2 : (Direct.mate p).1 ∈ Rs)
    · exfalso
      have hpq : p ≠ Direct.mate p := by obtain ⟨e,b⟩ := p; cases b <;> simp [Direct.mate]
      exact hpq (List.inj_on_of_nodup_map h.bdNodup h1 h2 rfl)

/-- A normal form representation depends only on the values of the map at valid indices. -/
theorem NFRep.congr_fun {row : List (ℕ × Bool)} {pay : NFPay K} {V V' : (ℕ → List ℕ) → K}
    (h : T.NFRep X ws pa word S row pay V) (same : ∀ col, V col = V' col) : T.NFRep X ws pa word S row pay V' := by
  obtain ⟨G,hJ,hb,ha,hV,hT⟩ := h
  exact ⟨G,hJ,hb,ha,fun col vc => (same col).symm.trans (hV col vc),hT⟩

/-- The two ends of one ribbon. -/
theorem ends_eq {q p : ℕ × Bool} (e : q.1 = p.1) : q = p ∨ q = Direct.mate p := by
  obtain ⟨qe,qb⟩ := q
  obtain ⟨pe,pb⟩ := p
  simp only at e
  subst e
  cases qb <;> cases pb <;> simp [Direct.mate]

/-- **A fusion keeps the state of the fusion of the disk**, with one internal ribbon less. -/
theorem FuseNet.fuse {cross : List ℕ} (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ}
    {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z)
    {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K} {rest : List (List (ℕ × Bool) × NFPay K)}
    (hs : fuseSplit nodes = some (p,x,y,rest)) :
    T.FuseNet X ws pa word S es (X.fuseNF F ws pa p x y :: rest) (Rs.erase p.1) Bd Z := by
  obtain ⟨perm,hp,hq⟩ := fuseSplit_spec hs
  set e := p.1 with he_def
  set L := x.1.drop (x.1.idxOf p + 1) ++ x.1.take (x.1.idxOf p)
  set Rr := y.1.drop (y.1.idxOf (Direct.mate p) + 1) ++ y.1.take (y.1.idxOf (Direct.mate p))
  have xL : x.1.Perm (p :: L) := (List.rotate_perm _ _).symm.trans (by rw [rotate_idxOf hp])
  have yR : y.1.Perm (Direct.mate p :: Rr) := (List.rotate_perm _ _).symm.trans (by rw [rotate_idxOf hq])
  have fst : (X.fuseNF F ws pa p x y).1 = Rr ++ L := FoldedExtraction.fuseNF_fst hp hq
  clear_value L Rr
  have inX : ∀ q ∈ x.1, q ∈ nodes.flatMap Prod.fst := fun q hq' =>
    List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hq'⟩
  have inY : ∀ q ∈ y.1, q ∈ nodes.flatMap Prod.fst := fun q hq' =>
    List.mem_flatMap.mpr ⟨y,perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self),hq'⟩
  have eRs : e ∈ Rs := h.ribbon (inX p hp) (inY _ hq)
  have allPorts : (nodes.flatMap Prod.fst).Perm (p :: Direct.mate p :: ((Rr ++ L) ++ rest.flatMap Prod.fst)) := by
    have h1 := List.Perm.flatMap_right Prod.fst perm
    simp only [List.flatMap_cons] at h1
    refine h1.trans ?_
    have h2 := (xL.append (yR.append (List.Perm.refl (rest.flatMap Prod.fst))))
    refine h2.trans ?_
    rw [List.cons_append,List.cons_append]
    refine List.Perm.cons _ ((List.perm_middle).trans (List.Perm.cons _ ?_))
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have ndPorts : (p :: Direct.mate p :: ((Rr ++ L) ++ rest.flatMap Prod.fst)).Nodup :=
    allPorts.nodup_iff.mp h.nodup_ports
  have newPorts : ((Rr ++ L) ++ rest.flatMap Prod.fst).Perm (bothEnds (Rs.erase e) ++ Bd) := by
    have := (allPorts.symm.trans h.ports).trans ((perm_ends eRs).append_right Bd)
    exact this.cons_inv.cons_inv
  have noE : ∀ q ∈ (Rr ++ L) ++ rest.flatMap Prod.fst, q.1 ≠ e := by
    intro q hq' he'
    rcases ends_eq he' with rfl | rfl
    · exact (List.nodup_cons.mp ndPorts).1 (List.mem_cons_of_mem _ hq')
    · exact (List.nodup_cons.mp (List.nodup_cons.mp ndPorts).2).1 hq'
  refine ⟨h.nodup.erase e,?_,fun q hq' hqR => h.bd_out q hq' (List.mem_of_mem_erase hqR),h.bdNodup,?_,?_⟩
  · rw [List.flatMap_cons,fst]
    exact newPorts
  · intro q hq'
    rw [List.flatMap_cons,fst] at hq'
    rcases List.mem_append.mp hq' with hq' | hq'
    · rcases List.mem_append.mp hq' with hq' | hq'
      · exact h.inEs q (inY q (yR.symm.subset (List.mem_cons_of_mem _ hq')))
      · exact h.inEs q (inX q (xL.symm.subset (List.mem_cons_of_mem _ hq')))
    · obtain ⟨z,hz,hqz⟩ := List.mem_flatMap.mp hq'
      exact h.inEs q (List.mem_flatMap.mpr ⟨z,perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)),hqz⟩)
  · obtain ⟨A,hA,repA,hZ⟩ := h.value
    have hsA : (fuseSplit A).map (fun q => (q.1,mapSnd Prod.fst q.2.1,mapSnd Prod.fst q.2.2.1,
        q.2.2.2.map (mapSnd Prod.fst))) = some (p,x,y,rest) := by
      rw [← fuseSplit_mapSnd,hA,hs]
    obtain ⟨⟨p',xa,ya,restA⟩,hsA',hq'⟩ := Option.map_eq_some_iff.mp hsA
    simp only [Prod.mk.injEq] at hq'
    obtain ⟨hp1,rfl,rfl,rfl⟩ := hq'
    subst p'
    obtain ⟨permA,_,_⟩ := fuseSplit_spec hsA'
    have repX := repA xa (permA.symm.subset List.mem_cons_self)
    have repY := repA ya (permA.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    let V' : (ℕ → List ℕ) → K := fun col =>
      sumOver T.alphabet.dim (word e) fun l => xa.2.2 (Function.update col e l) * ya.2.2 (Function.update col e l)
    refine ⟨(Rr ++ L,((X.fuseNF F ws pa p (mapSnd Prod.fst xa) (mapSnd Prod.fst ya)).2,V')) :: restA,?_,?_,?_⟩
    · simp only [List.map_cons,mapSnd,← fst]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨?_,?_⟩
        · have r := FoldedExtraction.NFRep.fuseNF fits pf hp hq (fun q hq' => h.inEs q (inX q hq'))
            (fun q hq' => h.inEs q (inY q hq')) (by rw [fst]; exact fun q hq' => noE q (List.mem_append_left _ hq'))
            repX.1 repY.1
          simp only [fst] at r
          exact NFRep.congr_fun r fun col => sumOver_congr T.alphabet.dim _ fun l _ => mul_comm _ _
        · intro col col' agree
          simp only [V']
          refine sumOver_congr T.alphabet.dim _ fun l _ => ?_
          have ag : ∀ (r : List (ℕ × Bool)), (∀ q ∈ r, q.1 = e ∨ q ∈ Rr ++ L) →
              ∀ q ∈ r, Function.update col e l q.1 = Function.update col' e l q.1 := by
            intro r hr q hq'
            by_cases hqe : q.1 = e
            · rw [hqe,Function.update_self,Function.update_self]
            · rw [Function.update_of_ne hqe,Function.update_of_ne hqe]
              exact agree q ((hr q hq').resolve_left hqe)
          rw [repX.2 _ _ (ag xa.1 fun q hq' => by
              rcases List.mem_cons.mp (xL.subset hq') with rfl | hq'
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_right _ hq')),
            repY.2 _ _ (ag ya.1 fun q hq' => by
              rcases List.mem_cons.mp (yR.subset hq') with rfl | hq'
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_left _ hq'))]
      · exact repA a (permA.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
    · intro col
      rw [hZ col,sumCol_last (D := T.alphabet.dim) h.nodup eRs]
      congr 1
      funext c
      have prodPerm : ∀ c'' : ℕ → List ℕ, (A.map fun a => a.2.2 c'').prod =
          xa.2.2 c'' * (ya.2.2 c'' * (restA.map fun a => a.2.2 c'').prod) := by
        intro c''
        rw [(permA.map fun a => a.2.2 c'').prod_eq]
        simp
      have restSame : ∀ l, (restA.map fun a => a.2.2 (Function.update c e l)).prod =
          (restA.map fun a => a.2.2 c).prod := by
        intro l
        congr 1
        refine List.map_congr_left fun a ha => ?_
        refine (repA a (permA.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))).2 _ _ fun q hq' => ?_
        have qe : q.1 ≠ e := noE q (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨mapSnd Prod.fst a,List.mem_map_of_mem ha,hq'⟩))
        exact Function.update_of_ne qe _ _
      simp only [prodPerm,restSame,← mul_assoc]
      rw [sumOver_mul_const]
      simp [V']

/-- **A cap keeps the state of the fusion of the disk**, with one internal ribbon less. -/
theorem FuseNet.cap {cross : List ℕ} (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ}
    {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z)
    {p : ℕ × Bool} {x : List (ℕ × Bool) × NFPay K} {rest : List (List (ℕ × Bool) × NFPay K)}
    (hs : capSplit nodes = some (p,x,rest)) :
    T.FuseNet X ws pa word S es (X.capLoopNF F ws pa p x :: rest) (Rs.erase p.1) Bd Z := by
  obtain ⟨perm,hp,adj⟩ := capSplit_spec hs
  obtain ⟨R,hR⟩ := rotate_of_adjacentIn hp adj
  set e := p.1 with he_def
  have xR : x.1.Perm (p :: Direct.mate p :: R) := (List.rotate_perm _ _).symm.trans (by rw [hR])
  have inX : ∀ q ∈ x.1, q ∈ nodes.flatMap Prod.fst := fun q hq' =>
    List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hq'⟩
  have eRs : e ∈ Rs := h.ribbon (inX p hp) (inX _ (xR.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
  have allPorts : (nodes.flatMap Prod.fst).Perm (p :: Direct.mate p :: (R ++ rest.flatMap Prod.fst)) := by
    have h1 := List.Perm.flatMap_right Prod.fst perm
    simp only [List.flatMap_cons] at h1
    exact h1.trans (xR.append_right _)
  have ndPorts : (p :: Direct.mate p :: (R ++ rest.flatMap Prod.fst)).Nodup := allPorts.nodup_iff.mp h.nodup_ports
  have newPorts : (R ++ rest.flatMap Prod.fst).Perm (bothEnds (Rs.erase e) ++ Bd) := by
    have := (allPorts.symm.trans h.ports).trans ((perm_ends eRs).append_right Bd)
    exact this.cons_inv.cons_inv
  have noE : ∀ q ∈ R ++ rest.flatMap Prod.fst, q.1 ≠ e := by
    intro q hq' he'
    rcases ends_eq he' with rfl | rfl
    · exact (List.nodup_cons.mp ndPorts).1 (List.mem_cons_of_mem _ hq')
    · exact (List.nodup_cons.mp (List.nodup_cons.mp ndPorts).2).1 hq'
  have fst : (X.capLoopNF F ws pa p x).1 = R := by
    simp [FoldedExtraction.capLoopNF,FoldedExtraction.rotKNF_fst,hR]
  refine ⟨h.nodup.erase e,?_,fun q hq' hqR => h.bd_out q hq' (List.mem_of_mem_erase hqR),h.bdNodup,?_,?_⟩
  · rw [List.flatMap_cons,fst]
    exact newPorts
  · intro q hq'
    rw [List.flatMap_cons,fst] at hq'
    rcases List.mem_append.mp hq' with hq' | hq'
    · exact h.inEs q (inX q (xR.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq'))))
    · obtain ⟨z,hz,hqz⟩ := List.mem_flatMap.mp hq'
      exact h.inEs q (List.mem_flatMap.mpr ⟨z,perm.symm.subset (List.mem_cons_of_mem _ hz),hqz⟩)
  · obtain ⟨A,hA,repA,hZ⟩ := h.value
    have hsA : (capSplit A).map (fun q => (q.1,mapSnd Prod.fst q.2.1,q.2.2.map (mapSnd Prod.fst))) =
        some (p,x,rest) := by
      rw [← capSplit_mapSnd,hA,hs]
    obtain ⟨⟨p',xa,restA⟩,hsA',hq'⟩ := Option.map_eq_some_iff.mp hsA
    simp only [Prod.mk.injEq] at hq'
    obtain ⟨hp1,rfl,rfl⟩ := hq'
    subst p'
    obtain ⟨permA,_,_⟩ := capSplit_spec hsA'
    have repX := repA xa (permA.symm.subset List.mem_cons_self)
    let V' : (ℕ → List ℕ) → K := fun col =>
      sumOver T.alphabet.dim (word e) fun l => xa.2.2 (Function.update col e l)
    refine ⟨(R,((X.capLoopNF F ws pa p (mapSnd Prod.fst xa)).2,V')) :: restA,?_,?_,?_⟩
    · simp only [List.map_cons,mapSnd,← fst]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨?_,?_⟩
        · have r := FoldedExtraction.NFRep.capLoopNF fits pf hR (fun q hq' => h.inEs q (inX q hq'))
            (fun q hq' => noE q (List.mem_append_left _ hq')) repX.1
          simp only [fst] at r
          exact r
        · intro col col' agree
          simp only [V']
          refine sumOver_congr T.alphabet.dim _ fun l _ => repX.2 _ _ fun q hq' => ?_
          by_cases hqe : q.1 = e
          · rw [hqe,Function.update_self,Function.update_self]
          · rw [Function.update_of_ne hqe,Function.update_of_ne hqe]
            rcases List.mem_cons.mp (xR.subset hq') with rfl | hq''
            · exact absurd rfl hqe
            rcases List.mem_cons.mp hq'' with rfl | hq''
            · exact absurd rfl hqe
            exact agree q hq''
      · exact repA a (permA.symm.subset (List.mem_cons_of_mem _ ha))
    · intro col
      rw [hZ col,sumCol_last (D := T.alphabet.dim) h.nodup eRs]
      congr 1
      funext c
      have prodPerm : ∀ c'' : ℕ → List ℕ, (A.map fun a => a.2.2 c'').prod =
          xa.2.2 c'' * (restA.map fun a => a.2.2 c'').prod := by
        intro c''
        rw [(permA.map fun a => a.2.2 c'').prod_eq]
        simp
      have restSame : ∀ l, (restA.map fun a => a.2.2 (Function.update c e l)).prod =
          (restA.map fun a => a.2.2 c).prod := by
        intro l
        congr 1
        refine List.map_congr_left fun a ha => ?_
        refine (repA a (permA.symm.subset (List.mem_cons_of_mem _ ha))).2 _ _ fun q hq' => ?_
        have qe : q.1 ≠ e := noE q (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨mapSnd Prod.fst a,List.mem_map_of_mem ha,hq'⟩))
        exact Function.update_of_ne qe _ _
      simp only [prodPerm,restSame]
      rw [sumOver_mul_const]
      simp [V']

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) (F : FuseAddrs)
  (ws : WordProgram) (pa : ℕ × Bool → ℕ)

/-- **One step of the fusion**: a fusion along the first ribbon between two nodes, otherwise a cap of the first ribbon
with adjacent ends at one node, otherwise nothing (Section 14, the greedy planar elimination). -/
def elimStepNF (nodes : List (List (ℕ × Bool) × NFPay K)) : List (List (ℕ × Bool) × NFPay K) :=
  match fuseSplit nodes with
  | some (p,x,y,rest) => X.fuseNF F ws pa p x y :: rest
  | none =>
    match capSplit nodes with
    | some (p,x,rest) => X.capLoopNF F ws pa p x :: rest
    | none => nodes

/-- `k` steps of the fusion. -/
def eliminateNF : ℕ → List (List (ℕ × Bool) × NFPay K) → List (List (ℕ × Bool) × NFPay K)
  | 0, nodes => nodes
  | k + 1, nodes => eliminateNF k (X.elimStepNF F ws pa nodes)

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {es : List ℕ}

/-- **One step keeps the state of the fusion**: one internal ribbon less, unless no move applies. -/
theorem FuseNet.step {cross : List ℕ} (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {nodes : List (List (ℕ × Bool) × NFPay K)} {Rs : List ℕ}
    {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} (h : T.FuseNet X ws pa word S es nodes Rs Bd Z) :
    ∃ Rs', T.FuseNet X ws pa word S es (X.elimStepNF F ws pa nodes) Rs' Bd Z := by
  unfold FoldedExtraction.elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    exact ⟨_,h.fuse fits pf hf⟩
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      exact ⟨_,h.cap fits pf hc⟩
    | none => exact ⟨Rs,h⟩

/-- **The fusion keeps its state**, for any number of steps. -/
theorem FuseNet.eliminate {cross : List ℕ} (fits : T.FuseFits X F ws cross)
    (pf : PortsFit ws cross pa word es) {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K} :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)) (Rs : List ℕ),
      T.FuseNet X ws pa word S es nodes Rs Bd Z →
        ∃ Rs', T.FuseNet X ws pa word S es (X.eliminateNF F ws pa k nodes) Rs' Bd Z
  | 0, _, Rs, h => ⟨Rs,h⟩
  | k + 1, _, _, h => by
    obtain ⟨Rs',h'⟩ := h.step fits pf
    exact FuseNet.eliminate fits pf k _ Rs' h'

/-- **A fused disk**: when the state has one node whose ports are the boundary ports, the value is the node's state. -/
theorem FuseNet.final {x : List (ℕ × Bool) × NFPay K} {Rs : List ℕ} {Bd : List (ℕ × Bool)} {Z : (ℕ → List ℕ) → K}
    (h : T.FuseNet X ws pa word S es [x] Rs Bd Z) (hx : x.1.Perm Bd) :
    ∃ V, T.NFRep X ws pa word S x.1 x.2 V ∧ ∀ col, Z col = V col := by
  have lens := h.ports.length_eq
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,hx.length_eq] at lens
  have hRs : Rs = [] := by
    have : (bothEnds Rs).length = 0 := by omega
    cases Rs with
    | nil => rfl
    | cons e Rs => simp [bothEnds] at this
  subst hRs
  obtain ⟨A,hA,repA,hZ⟩ := h.value
  obtain ⟨a,rfl⟩ : ∃ a, A = [a] := by
    rcases A with _ | ⟨a,_ | ⟨b,A⟩⟩
    · simp at hA
    · exact ⟨a,rfl⟩
    · simp at hA
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hA
  subst hA
  refine ⟨a.2.2,(repA a List.mem_cons_self).1,fun col => ?_⟩
  rw [hZ col]
  simp [sumCol]

end ReplayTable

end SymPlGH.Record.Direct
