module

public import SymPlGH.Even.Direct.Compile.CompileGreedy
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# The value of the network along the elimination

Lemmas 14.23 and 14.34 (`Z_prog` is the contraction of
the drawing). During the elimination the value of the drawing is the contraction of the current
nodes over the remaining ribbons (`NetState`): every remaining ribbon has its two ends, with
opposite flags, among the ports of the nodes; every node represents a function of the assignments
that reads only the ribbons of its row; the value is the sum over the remaining ribbons of the
product of these functions. A fusion or a cap of the ribbon `e` sums `e` into the new node
(`NetState.elimStep`); when no ribbon remains the tensor product of the nodes has the value
(`NetState.closeNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

section MapSnd

variable {S' S'' : Type} (g : S' → S'')

/-- Change the second components of nodes. -/
abbrev mapSnd (x : List (ℕ × Bool) × S') : List (ℕ × Bool) × S'' := (x.1,g x.2)

/-- Mapping the second components keeps the rows. -/
theorem flatMap_mapSnd (l : List (List (ℕ × Bool) × S')) :
    (l.map (mapSnd g)).flatMap Prod.fst = l.flatMap Prod.fst := by
  simp [List.flatMap_map]

/-- Extraction by a row predicate commutes with mapping the second components. -/
theorem extractFirst_mapSnd (P : List (ℕ × Bool) → Bool) :
    ∀ l : List (List (ℕ × Bool) × S'), extractFirst (fun x => P x.1) (l.map (mapSnd g)) =
      (extractFirst (fun x => P x.1) l).map fun q => (mapSnd g q.1,q.2.map (mapSnd g))
  | [] => rfl
  | a :: l => by
    unfold extractFirst
    by_cases h : P a.1 = true
    · simp [h]
    · simp only [List.map_cons, mapSnd, h, Bool.false_eq_true, ↓reduceIte]
      rw [extractFirst_mapSnd P l, Option.map_map, Option.map_map]
      rfl

/-- The fusion predicate depends only on the rows. -/
theorem fusePred_mapSnd (l : List (List (ℕ × Bool) × S')) : fusePred (l.map (mapSnd g)) = fusePred l := by
  funext p
  unfold fusePred
  rw [extractFirst_mapSnd g (fun r => decide (p ∈ r))]
  cases extractFirst (fun x => decide (p ∈ x.1)) l with
  | none => rfl
  | some q =>
    simp only [Option.map_some]
    rw [extractFirst_mapSnd g (fun r => decide (mate p ∈ r))]
    simp

/-- The cap predicate depends only on the rows. -/
theorem capPred_mapSnd (l : List (List (ℕ × Bool) × S')) : capPred (l.map (mapSnd g)) = capPred l := by
  funext p
  unfold capPred
  rw [extractFirst_mapSnd g (fun r => decide (p ∈ r))]
  cases extractFirst (fun x => decide (p ∈ x.1)) l with
  | none => rfl
  | some q => rfl

/-- Fusion splits commute with mapping the second components. -/
theorem fuseSplit_mapSnd (l : List (List (ℕ × Bool) × S')) :
    fuseSplit (l.map (mapSnd g)) =
      (fuseSplit l).map fun q => (q.1,mapSnd g q.2.1,mapSnd g q.2.2.1,q.2.2.2.map (mapSnd g)) := by
  unfold fuseSplit
  rw [flatMap_mapSnd, fusePred_mapSnd]
  cases (l.flatMap Prod.fst).find? (fusePred l) with
  | none => rfl
  | some p =>
    simp only
    rw [extractFirst_mapSnd g (fun r => decide (p ∈ r))]
    cases extractFirst (fun x => decide (p ∈ x.1)) l with
    | none => rfl
    | some q =>
      simp only [Option.map_some]
      rw [extractFirst_mapSnd g (fun r => decide (mate p ∈ r))]
      cases extractFirst (fun x => decide (mate p ∈ x.1)) q.2 with
      | none => rfl
      | some r => rfl

/-- Cap splits commute with mapping the second components. -/
theorem capSplit_mapSnd (l : List (List (ℕ × Bool) × S')) :
    capSplit (l.map (mapSnd g)) = (capSplit l).map fun q => (q.1,mapSnd g q.2.1,q.2.2.map (mapSnd g)) := by
  unfold capSplit
  rw [flatMap_mapSnd, capPred_mapSnd]
  cases (l.flatMap Prod.fst).find? (capPred l) with
  | none => rfl
  | some p =>
    simp only
    rw [extractFirst_mapSnd g (fun r => decide (p ∈ r))]
    cases extractFirst (fun x => decide (p ∈ x.1)) l with
    | none => rfl
    | some q => rfl

end MapSnd

section Steps

variable {n : ℕ} {S : CouponSignature n}

/-- **One step of the elimination**: a fusion along the first ribbon between two nodes, otherwise a
cap of the first ribbon with adjacent ends at one node, otherwise nothing. -/
def elimStep (e0 : ℕ) (addr : ℕ → ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)) :
    List (List (ℕ × Bool) × CExpr S) :=
  match fuseSplit nodes with
  | some (p,x,y,rest) => fuseNodes e0 addr p.1 p.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (p,x,rest) => capLoop e0 addr p.1 p.2 x :: rest
    | none => nodes

/-- `k` steps of the elimination. -/
def eliminate (e0 : ℕ) (addr : ℕ → ℕ) : ℕ → List (List (ℕ × Bool) × CExpr S) → List (List (ℕ × Bool) × CExpr S)
  | 0, nodes => nodes
  | k + 1, nodes => eliminate e0 addr k (elimStep e0 addr nodes)

/-- The tensor product of the states of the nodes (the empty product reads the address `e0`). -/
def closeNodes (e0 : ℕ) : List (List (ℕ × Bool) × CExpr S) → CExpr S
  | [] => .identity (e0,false)
  | x :: rest => .tensor x.2 (closeNodes e0 rest)

/-- Both ends of each listed ribbon. -/
def bothEnds (Rs : List ℕ) : List (ℕ × Bool) := Rs.flatMap fun e => [(e,false),(e,true)]

/-- A function of the assignments reads only the ribbons of a row. -/
def Local {K : Type} (row : List (ℕ × Bool)) (V : (ℕ → List ℕ) → K) : Prop :=
  ∀ col col' : ℕ → List ℕ, (∀ p ∈ row, col p.1 = col' p.1) → V col = V col'

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {D : ℕ → ℕ} {addr : ℕ → ℕ} {e0 : ℕ}

variable (dim mat X ws D addr) in
/-- **The state of the elimination** (Section 14): the remaining ribbons are distinct,
their two ends are exactly the ports of the nodes, every node fits and represents a function
reading only its ribbons, and the value is the contraction of these functions over the remaining
ribbons. -/
structure NetState (nodes : List (List (ℕ × Bool) × CExpr S)) (Rs : List ℕ) (Z : K) : Prop where
  nodup : Rs.Nodup
  ports : (nodes.flatMap Prod.fst).Perm (bothEnds Rs)
  fits : ∀ x ∈ nodes, RowFits dim X ws D addr x.1
  value : ∃ A : List (List (ℕ × Bool) × (CExpr S × ((ℕ → List ℕ) → K))),
    A.map (mapSnd Prod.fst) = nodes ∧
    (∀ a ∈ A, NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) a.1 a.2.1 a.2.2 ∧
      Local a.1 a.2.2) ∧
    Z = sumCol D (ribbonWord ws addr) Rs (fun col => (A.map fun a => a.2.2 col).prod) (fun _ => [])

/-- Both ends of distinct ribbons are distinct. -/
theorem nodup_bothEnds {Rs : List ℕ} (h : Rs.Nodup) : (bothEnds Rs).Nodup := by
  unfold bothEnds
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => by simp, ?_⟩
  refine h.pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp [Function.onFun, List.disjoint_left, hab]

/-- Both ends of a ribbon followed by both ends of the rest are a permutation of all ends. -/
theorem bothEnds_erase {Rs : List ℕ} {e : ℕ} (he : e ∈ Rs) :
    (bothEnds Rs).Perm ((e,false) :: (e,true) :: bothEnds (Rs.erase e)) := by
  unfold bothEnds
  have := (List.perm_cons_erase he).flatMap_right fun e => [(e,false),(e,true)]
  simpa using this

/-- An end is among both ends exactly when its ribbon is. -/
theorem mem_bothEnds {Rs : List ℕ} {p : ℕ × Bool} : p ∈ bothEnds Rs ↔ p.1 ∈ Rs := by
  obtain ⟨e,b⟩ := p
  cases b <;> simp [bothEnds]

end Steps

section StepValue

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {D : ℕ → ℕ} {addr : ℕ → ℕ} {e0 : ℕ}

/-- Summing over assignments commutes with right multiplication by a constant. -/
theorem sumOver_mul_const (w : Word) (f : List ℕ → K) (c : K) :
    sumOver D w (fun l => f l * c) = sumOver D w f * c :=
  sumOver_mul_right w f c

/-- Summing one ribbon last. -/
theorem sumCol_last {Rs : List ℕ} (h : Rs.Nodup) {e : ℕ} (he : e ∈ Rs) (word : ℕ → Word)
    (f : (ℕ → List ℕ) → K) (c : ℕ → List ℕ) :
    sumCol D word Rs f c = sumCol D word (Rs.erase e) (fun c' => sumOver D (word e) fun l => f (Function.update c' e l)) c := by
  have toLast : Rs.Perm (Rs.erase e ++ [e]) := (List.perm_cons_erase he).trans (List.perm_append_singleton _ _).symm
  rw [sumCol_perm D word toLast h, sumCol_append]
  rfl

/-- Two ports of one ribbon among the ports: the two ends. -/
theorem ends_of_ports {ports : List (ℕ × Bool)} {Rs : List ℕ} (hp : ports.Perm (bothEnds Rs)) {q : ℕ × Bool}
    (hq : q ∈ ports) : q.1 ∈ Rs :=
  mem_bothEnds.mp (hp.subset hq)

/-- An end and its mate followed by the remaining ends are a permutation of all ends. -/
theorem perm_ends {Rs : List ℕ} {p : ℕ × Bool} (he : p.1 ∈ Rs) :
    (bothEnds Rs).Perm (p :: mate p :: bothEnds (Rs.erase p.1)) := by
  have := bothEnds_erase (Rs := Rs) he
  obtain ⟨e,b⟩ := p
  cases b
  · exact this
  · exact this.trans (List.Perm.swap _ _ _)

/-- **A fusion keeps the state of the elimination**, with one ribbon less. -/
theorem NetState.fuse (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = [])
    {nodes : List (List (ℕ × Bool) × CExpr S)} {Rs : List ℕ} {Z : K}
    (h : NetState dim mat X ws D addr nodes Rs Z)
    {p : ℕ × Bool} {x y : List (ℕ × Bool) × CExpr S} {rest : List (List (ℕ × Bool) × CExpr S)}
    (hs : fuseSplit nodes = some (p,x,y,rest)) :
    NetState dim mat X ws D addr (fuseNodes e0 addr p.1 p.2 x y :: rest) (Rs.erase p.1) Z := by
  obtain ⟨perm,hp,hq⟩ := fuseSplit_spec hs
  set e := p.1 with he_def
  set L := x.1.drop (x.1.idxOf p + 1) ++ x.1.take (x.1.idxOf p)
  set Rr := y.1.drop (y.1.idxOf (mate p) + 1) ++ y.1.take (y.1.idxOf (mate p))
  have xL : x.1.Perm (p :: L) := (List.rotate_perm _ _).symm.trans (by rw [rotate_idxOf hp])
  have yR : y.1.Perm (mate p :: Rr) := (List.rotate_perm _ _).symm.trans (by rw [rotate_idxOf hq])
  have fst : (fuseNodes e0 addr p.1 p.2 x y).1 = Rr ++ L := fuseNodes_fst hp hq
  clear_value L Rr
  have eRs : e ∈ Rs := ends_of_ports h.ports (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩)
  -- the ports, regrouped
  have allPorts : (nodes.flatMap Prod.fst).Perm (p :: mate p :: ((Rr ++ L) ++ rest.flatMap Prod.fst)) := by
    have h1 := List.Perm.flatMap_right Prod.fst perm
    simp only [List.flatMap_cons] at h1
    refine h1.trans ?_
    have h2 := (xL.append (yR.append (List.Perm.refl (rest.flatMap Prod.fst))))
    refine h2.trans ?_
    rw [List.cons_append, List.cons_append]
    refine List.Perm.cons _ ((List.perm_middle).trans (List.Perm.cons _ ?_))
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have ndPorts : (p :: mate p :: ((Rr ++ L) ++ rest.flatMap Prod.fst)).Nodup :=
    (allPorts.symm.trans h.ports).nodup_iff.mpr (nodup_bothEnds h.nodup)
  have newPorts : ((Rr ++ L) ++ rest.flatMap Prod.fst).Perm (bothEnds (Rs.erase e)) :=
    ((allPorts.symm.trans h.ports).trans (perm_ends eRs)).cons_inv.cons_inv
  have noE : ∀ q ∈ (Rr ++ L) ++ rest.flatMap Prod.fst, q.1 ≠ e := by
    intro q hq' he'
    have : q ∈ bothEnds Rs := h.ports.subset (allPorts.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq')))
    have q2 : q = p ∨ q = mate p := by
      obtain ⟨qe,qb⟩ := q
      obtain ⟨pe,pb⟩ := p
      simp only at he'
      subst he'
      cases qb <;> cases pb <;> simp
    rcases q2 with rfl | rfl
    · exact (List.nodup_cons.mp ndPorts).1 (List.mem_cons_of_mem _ hq')
    · exact (List.nodup_cons.mp (List.nodup_cons.mp ndPorts).2).1 hq'
  refine ⟨h.nodup.erase e,?_,?_,?_⟩
  · rw [List.flatMap_cons, fst]
    exact newPorts
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [fst]
      intro q hq'
      rcases List.mem_append.mp hq' with hq' | hq'
      · exact h.fits y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)) q
          (yR.symm.subset (List.mem_cons_of_mem _ hq'))
      · exact h.fits x (perm.symm.subset List.mem_cons_self) q (xL.symm.subset (List.mem_cons_of_mem _ hq'))
    · exact h.fits z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · obtain ⟨A,hA,repA,hZ⟩ := h.value
    have hsA : (fuseSplit A).map (fun q => (q.1,mapSnd Prod.fst q.2.1,mapSnd Prod.fst q.2.2.1,
        q.2.2.2.map (mapSnd Prod.fst))) = some (p,x,y,rest) := by
      rw [← fuseSplit_mapSnd, hA, hs]
    obtain ⟨⟨p',xa,ya,restA⟩,hsA',hq'⟩ := Option.map_eq_some_iff.mp hsA
    simp only [Prod.mk.injEq] at hq'
    obtain ⟨hp1,rfl,rfl,rfl⟩ := hq'
    subst p'
    obtain ⟨permA,_,_⟩ := fuseSplit_spec hsA'
    have repX := repA xa (permA.symm.subset List.mem_cons_self)
    have repY := repA ya (permA.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    let V' : (ℕ → List ℕ) → K := fun col =>
      sumOver D (ribbonWord ws addr e) fun l => xa.2.2 (Function.update col e l) * ya.2.2 (Function.update col e l)
    refine ⟨(Rr ++ L,((fuseNodes e0 addr p.1 p.2 (mapSnd Prod.fst xa) (mapSnd Prod.fst ya)).2,V')) :: restA,?_,?_,?_⟩
    · simp only [List.map_cons, mapSnd, ← fst]
      rfl
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨?_,?_⟩
        · have r := nodeRep_fuseNodes turns empty hp hq
            (h.fits _ (perm.symm.subset List.mem_cons_self))
            (h.fits _ (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
            (by rw [fst]; exact fun q hq' => noE q (List.mem_append_left _ hq')) repX.1 repY.1
          simp only [fst] at r
          exact r
        · intro col col' agree
          simp only [V']
          refine sumOver_congr D _ fun l _ => ?_
          have ag : ∀ (r : List (ℕ × Bool)), (∀ q ∈ r, q.1 = e ∨ q ∈ Rr ++ L) →
              ∀ q ∈ r, Function.update col e l q.1 = Function.update col' e l q.1 := by
            intro r hr q hq'
            by_cases hqe : q.1 = e
            · rw [hqe, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hqe, Function.update_of_ne hqe]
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
    · rw [hZ, sumCol_last h.nodup eRs]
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
      simp only [prodPerm, restSame, ← mul_assoc]
      rw [sumOver_mul_const]
      simp [V']

/-- **A cap keeps the state of the elimination**, with one ribbon less. -/
theorem NetState.cap (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = [])
    {nodes : List (List (ℕ × Bool) × CExpr S)} {Rs : List ℕ} {Z : K}
    (h : NetState dim mat X ws D addr nodes Rs Z)
    {p : ℕ × Bool} {x : List (ℕ × Bool) × CExpr S} {rest : List (List (ℕ × Bool) × CExpr S)}
    (hs : capSplit nodes = some (p,x,rest)) :
    NetState dim mat X ws D addr (capLoop e0 addr p.1 p.2 x :: rest) (Rs.erase p.1) Z := by
  obtain ⟨perm,hp,adj⟩ := capSplit_spec hs
  obtain ⟨R,hR⟩ := rotate_of_adjacentIn hp adj
  set e := p.1 with he_def
  have xR : x.1.Perm (p :: mate p :: R) := (List.rotate_perm _ _).symm.trans (by rw [hR])
  have eRs : e ∈ Rs := ends_of_ports h.ports (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩)
  have allPorts : (nodes.flatMap Prod.fst).Perm (p :: mate p :: (R ++ rest.flatMap Prod.fst)) := by
    have h1 := List.Perm.flatMap_right Prod.fst perm
    simp only [List.flatMap_cons] at h1
    exact h1.trans (xR.append_right _)
  have ndPorts : (p :: mate p :: (R ++ rest.flatMap Prod.fst)).Nodup :=
    (allPorts.symm.trans h.ports).nodup_iff.mpr (nodup_bothEnds h.nodup)
  have newPorts : (R ++ rest.flatMap Prod.fst).Perm (bothEnds (Rs.erase e)) :=
    ((allPorts.symm.trans h.ports).trans (perm_ends eRs)).cons_inv.cons_inv
  have noE : ∀ q ∈ R ++ rest.flatMap Prod.fst, q.1 ≠ e := by
    intro q hq' he'
    have q2 : q = p ∨ q = mate p := by
      obtain ⟨qe,qb⟩ := q
      obtain ⟨pe,pb⟩ := p
      simp only at he'
      subst he'
      cases qb <;> cases pb <;> simp
    rcases q2 with rfl | rfl
    · exact (List.nodup_cons.mp ndPorts).1 (List.mem_cons_of_mem _ hq')
    · exact (List.nodup_cons.mp (List.nodup_cons.mp ndPorts).2).1 hq'
  have fitx := h.fits x (perm.symm.subset List.mem_cons_self)
  have capped := fun {V : (ℕ → List ℕ) → K} (r : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D)
      (addr := addr) x.1 x.2 V) =>
    nodeRep_capLoop (e0 := e0) turns empty hR fitx (fun q hq' => noE q (List.mem_append_left _ hq')) r
  have fst : (capLoop e0 addr p.1 p.2 x).1 = R := by
    simp [capLoop, rotK_fst, hR]
  refine ⟨h.nodup.erase e,?_,?_,?_⟩
  · rw [List.flatMap_cons, fst]
    exact newPorts
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [fst]
      intro q hq'
      exact fitx q (xR.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq')))
    · exact h.fits z (perm.symm.subset (List.mem_cons_of_mem _ hz))
  · obtain ⟨A,hA,repA,hZ⟩ := h.value
    have hsA : (capSplit A).map (fun q => (q.1,mapSnd Prod.fst q.2.1,q.2.2.map (mapSnd Prod.fst))) =
        some (p,x,rest) := by
      rw [← capSplit_mapSnd, hA, hs]
    obtain ⟨⟨p',xa,restA⟩,hsA',hq'⟩ := Option.map_eq_some_iff.mp hsA
    simp only [Prod.mk.injEq] at hq'
    obtain ⟨hp1,rfl,rfl⟩ := hq'
    subst p'
    obtain ⟨permA,_,_⟩ := capSplit_spec hsA'
    have repX := repA xa (permA.symm.subset List.mem_cons_self)
    let V' : (ℕ → List ℕ) → K := fun col =>
      sumOver D (ribbonWord ws addr e) fun l => xa.2.2 (Function.update col e l)
    refine ⟨(R,((capLoop e0 addr p.1 p.2 (mapSnd Prod.fst xa)).2,V')) :: restA,?_,?_,?_⟩
    · simp only [List.map_cons, mapSnd, ← fst]
      rfl
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨?_,?_⟩
        · have r := (capped repX.1).2
          simp only [fst] at r
          exact r
        · intro col col' agree
          simp only [V']
          refine sumOver_congr D _ fun l _ => repX.2 _ _ fun q hq' => ?_
          by_cases hqe : q.1 = e
          · rw [hqe, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hqe, Function.update_of_ne hqe]
            rcases List.mem_cons.mp (xR.subset hq') with rfl | hq''
            · exact absurd rfl hqe
            rcases List.mem_cons.mp hq'' with rfl | hq''
            · exact absurd rfl hqe
            exact agree q hq''
      · exact repA a (permA.symm.subset (List.mem_cons_of_mem _ ha))
    · rw [hZ, sumCol_last h.nodup eRs]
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
      simp only [prodPerm, restSame]
      rw [sumOver_mul_const]
      simp [V']

/-- The port of a fusion split of a network state is a ribbon of the state. -/
theorem fuseSplit_ribbon {nodes : List (List (ℕ × Bool) × CExpr S)} {Rs : List ℕ} {Z : K}
    (h : NetState dim mat X ws D addr nodes Rs Z)
    {p : ℕ × Bool} {x y : List (ℕ × Bool) × CExpr S} {rest : List (List (ℕ × Bool) × CExpr S)}
    (hs : fuseSplit nodes = some (p,x,y,rest)) : p.1 ∈ Rs := by
  obtain ⟨perm,hp,_⟩ := fuseSplit_spec hs
  exact ends_of_ports h.ports (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩)

/-- The port of a cap split of a network state is a ribbon of the state. -/
theorem capSplit_ribbon {nodes : List (List (ℕ × Bool) × CExpr S)} {Rs : List ℕ} {Z : K}
    (h : NetState dim mat X ws D addr nodes Rs Z)
    {p : ℕ × Bool} {x : List (ℕ × Bool) × CExpr S} {rest : List (List (ℕ × Bool) × CExpr S)}
    (hs : capSplit nodes = some (p,x,rest)) : p.1 ∈ Rs := by
  obtain ⟨perm,hp,_⟩ := capSplit_spec hs
  exact ends_of_ports h.ports (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩)

/-- **One step keeps the state**: one ribbon less, unless no move applies. -/
theorem NetState.step (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = [])
    {nodes : List (List (ℕ × Bool) × CExpr S)} {Rs : List ℕ} {Z : K}
    (h : NetState dim mat X ws D addr nodes Rs Z) :
    ∃ Rs', NetState dim mat X ws D addr (elimStep e0 addr nodes) Rs' Z ∧
      (Rs'.length + 1 = Rs.length ∨ (fuseSplit nodes = none ∧ capSplit nodes = none ∧ Rs' = Rs)) := by
  unfold elimStep
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    have eRs := fuseSplit_ribbon h hf
    exact ⟨Rs.erase p.1,h.fuse turns empty hf,Or.inl (by rw [List.length_erase_of_mem eRs]; have := List.length_pos_of_mem eRs; omega)⟩
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      have eRs := capSplit_ribbon h hc
      exact ⟨Rs.erase p.1,h.cap turns empty hc,Or.inl (by rw [List.length_erase_of_mem eRs]; have := List.length_pos_of_mem eRs; omega)⟩
    | none => exact ⟨Rs,h,Or.inr ⟨rfl,rfl,rfl⟩⟩

/-- **With no ribbon left the tensor product of the nodes has the value.** -/
theorem NetState.close (empty : ws.word e0 = []) {nodes : List (List (ℕ × Bool) × CExpr S)} {Z : K}
    (h : NetState dim mat X ws D addr nodes [] Z) :
    WDenotes dim mat X ws (closeNodes e0 nodes) [] [] fun _ _ => Z := by
  obtain ⟨A,hA,repA,hZ⟩ := h.value
  have noPorts : nodes.flatMap Prod.fst = [] := List.Perm.eq_nil (by simpa [bothEnds] using h.ports)
  have rows : ∀ a ∈ A, a.1 = [] := by
    intro a ha
    have : (mapSnd Prod.fst a).1 ∈ (A.map (mapSnd Prod.fst)).map Prod.fst :=
      List.mem_map_of_mem (List.mem_map_of_mem ha)
    rw [hA] at this
    rw [List.flatMap_eq_nil_iff] at noPorts
    obtain ⟨z,hz,he⟩ := List.mem_map.mp this
    have := noPorts z hz
    rw [he] at this
    exact this
  have hZ' : Z = (A.map fun a => a.2.2 fun _ => []).prod := by rw [hZ]; rfl
  rw [hZ', ← hA]
  clear hA hZ hZ' h noPorts
  induction A with
  | nil =>
    have i := wdenotes_identity (dim := dim) (mat := mat) (X := X) (ws := ws) (e0,false)
    have i' := i.cast (show portWordAt ws (e0,false) = [] by simp [portWordAt, empty])
      (show portWordAt ws (e0,false) = [] by simp [portWordAt, empty])
    refine i'.congr_valid (D := D) (fun a h => absurd h List.not_mem_nil) (fun a h => absurd h List.not_mem_nil) ?_
    intro o i _ _
    simp_all [valid_nil_iff]
  | cons a A ih =>
    have ra := repA a List.mem_cons_self
    obtain ⟨F,hF,hV⟩ := ra.1
    have a1 := rows a List.mem_cons_self
    have hF' : WDenotes dim mat X ws a.2.1 [] [] fun o _ => F o := hF.cast rfl (by rw [a1]; rfl)
    have t := wdenotes_tensor hF' (ih (fun b hb => repA b (List.mem_cons_of_mem _ hb))
      (fun b hb => rows b (List.mem_cons_of_mem _ hb)))
    refine (t.cast rfl rfl).congr_valid (D := D) (fun a h => absurd h List.not_mem_nil)
      (fun a h => absurd h List.not_mem_nil) ?_
    intro o i ho _
    rw [List.append_nil, valid_nil_iff] at ho
    subst ho
    have := hV (fun _ => []) (by rw [a1]; intro q hq; simp at hq)
    simp only [a1, rowColour_nil] at this
    simp [this]

end StepValue

end SymPlGH.Record.Direct
