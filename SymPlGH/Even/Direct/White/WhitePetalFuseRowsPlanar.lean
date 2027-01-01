module

public import SymPlGH.Even.Direct.White.WhitePetalFusePlanar

@[expose] public section

attribute [local simp] Function.swap

/-!
# The greedy elimination of a plane disk with a row of boundary ports

Section 14: the rows of the nodes of a disk with the boundary ports
`Bd`, closed by an outer row reading their other ends in reverse order, are the vertex rows of a plane map. When the
boundary ports lie in one piece (`RowsJoined`: any two of them lie in rows joined by a chain of rows linked by ribbons),
a fusion and a cap keep this (`RowsJoined.fuse`, `RowsJoined.cap`), and without a fusion or a cap the boundary ports lie
at one node (`RowsJoined.one`) and the ports of the nodes, read from the first boundary port, are the boundary ports in
order (`PlanarRows.rowProgress`). Contracting the first boundary ribbon closes the disk into one row `Wp ++ Xp`, the
outer row followed by the node; its adjacent loops are boundary ribbons at the two seams, and peeling them shows that the
node reads the outer row backwards (`peel_split`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows

section Cyclic

/-- **The port after a port in a cyclic row**: the two are consecutive in the row read as a line, or the first is the
last port of the row and the second its first port. -/
theorem cyc_next {L : List (ℕ × Bool)} {p q : ℕ × Bool} {R : List (ℕ × Bool)} (hp : p ∈ L)
    (h : L.rotate (L.idxOf p) = p :: q :: R) :
    (∃ A B, L = A ++ p :: q :: B) ∨ L = q :: (R ++ [p]) := by
  have hlt : L.idxOf p < L.length := List.idxOf_lt_length_of_mem hp
  have hRot : L.rotate (L.idxOf p) = L.drop (L.idxOf p) ++ L.take (L.idxOf p) :=
    List.rotate_eq_drop_append_take hlt.le
  by_cases hlast : L.idxOf p + 1 < L.length
  · left
    obtain ⟨D,hD⟩ : ∃ D, L.drop (L.idxOf p) = p :: q :: D := by
      have hlen : 2 ≤ (L.drop (L.idxOf p)).length := by rw [List.length_drop]; omega
      rcases hd : L.drop (L.idxOf p) with _ | ⟨c,_ | ⟨c',D⟩⟩
      · rw [hd] at hlen; simp at hlen
      · rw [hd] at hlen; simp at hlen
      · rw [h,hd] at hRot
        simp only [List.cons_append,List.cons.injEq] at hRot
        exact ⟨D,by rw [← hRot.1,← hRot.2.1]⟩
    exact ⟨L.take (L.idxOf p),D,by rw [← hD,List.take_append_drop]⟩
  · right
    have hdrop : L.drop (L.idxOf p) = [p] := by
      rw [List.drop_eq_getElem_cons hlt,List.getElem_idxOf hlt,List.drop_eq_nil_iff.mpr (by omega)]
    have htake : L.take (L.idxOf p) = q :: R := by
      rw [h,hdrop] at hRot
      simpa using hRot.symm
    rw [← List.take_append_drop (L.idxOf p) L,htake,hdrop]
    rfl

/-- Two consecutive ports of a concatenation are consecutive in one part or straddle the two. -/
theorem append_eq_split {Wp Xp A B : List (ℕ × Bool)} {p q : ℕ × Bool} (h : Wp ++ Xp = A ++ p :: q :: B) :
    (∃ B', Wp = A ++ p :: q :: B') ∨ (∃ A', Xp = A' ++ p :: q :: B) ∨ (Wp = A ++ [p] ∧ Xp = q :: B) := by
  rcases List.append_eq_append_iff.mp h with ⟨a',_,hX⟩ | ⟨c',hW,hpq⟩
  · exact Or.inr (Or.inl ⟨a',hX⟩)
  · rcases c' with _ | ⟨c1,c'⟩
    · exact Or.inr (Or.inl ⟨[],by simpa using hpq.symm⟩)
    · simp only [List.cons_append,List.cons.injEq] at hpq
      obtain ⟨rfl,hpq⟩ := hpq
      rcases c' with _ | ⟨c2,c''⟩
      · exact Or.inr (Or.inr ⟨hW,by simpa using hpq.symm⟩)
      · simp only [List.cons_append,List.cons.injEq] at hpq
        obtain ⟨rfl,_⟩ := hpq
        exact Or.inl ⟨c'',hW⟩

/-- Removing the two ends of one ribbon from the first of closed rows keeps them closed and without repeated ports. -/
theorem closed_remove {V V' : List (ℕ × Bool)} {Rest : List (List (ℕ × Bool))} {p : ℕ × Bool}
    (hV : V.Perm (p :: Direct.mate p :: V')) (nd : (V :: Rest).flatten.Nodup)
    (loops : ∀ r ∈ V :: Rest, ∀ q ∈ r, Direct.mate q ∈ r) :
    (V' :: Rest).flatten.Nodup ∧ ∀ r ∈ V' :: Rest, ∀ q ∈ r, Direct.mate q ∈ r := by
  have nd2 : (p :: Direct.mate p :: (V' ++ Rest.flatten)).Nodup := by
    have := (hV.append_right Rest.flatten).nodup_iff.mp (by simpa [List.flatten_cons] using nd)
    simpa using this
  have ndV : (p :: Direct.mate p :: V').Nodup := hV.nodup_iff.mp
    (List.nodup_append.mp (by simpa [List.flatten_cons] using nd)).1
  refine ⟨by simpa [List.flatten_cons] using (List.nodup_cons.mp (List.nodup_cons.mp nd2).2).2,?_⟩
  intro r hr q hq
  rcases List.mem_cons.mp hr with rfl | hr
  · have hqV : q ∈ V := hV.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
    have hm := hV.subset (loops V List.mem_cons_self q hqV)
    rcases List.mem_cons.mp hm with h1 | h1
    · exfalso
      have : q = Direct.mate p := by rw [← mate_mate_port q,h1]
      exact (List.nodup_cons.mp (List.nodup_cons.mp ndV).2).1 (this ▸ hq)
    rcases List.mem_cons.mp h1 with h2 | h2
    · exfalso
      have : q = p := by rw [← mate_mate_port q,h2,mate_mate_port]
      exact (List.nodup_cons.mp ndV).1 (List.mem_cons_of_mem _ (this ▸ hq))
    · exact h2
  · exact loops r (List.mem_cons_of_mem _ hr) q hq

/-- **One peeling step of a split row**: plane closed rows `(Wp ++ Xp) :: Rest` all of whose edges are loops, with no
adjacent loop in `Rest`, no consecutive loop in the lines `Wp` and `Xp`, and the ports of `Wp` the other ends of ports of
`Xp`: either they have no ports, or a loop at one of the two seams of `Wp` and `Xp`, deleted, leaves plane rows. -/
theorem peel_split_step {Wp Xp : List (ℕ × Bool)} {Rest : List (List (ℕ × Bool))}
    (plane : PlanarRows ((Wp ++ Xp) :: Rest)) (nd : ((Wp ++ Xp) :: Rest).flatten.Nodup)
    (loops : ∀ r ∈ (Wp ++ Xp) :: Rest, ∀ q ∈ r, Direct.mate q ∈ r)
    (restAdj : ∀ r ∈ Rest, ∀ q ∈ r, adjacentIn r q = false) (lineW : RowLineFree Wp) (lineX : RowLineFree Xp)
    (wx : ∀ q ∈ Wp, Direct.mate q ∈ Xp) :
    ((Wp ++ Xp) :: Rest).flatten = [] ∨
      (∃ A B p, Wp = A ++ [p] ∧ Xp = Direct.mate p :: B ∧ PlanarRows ((A ++ B) :: Rest)) ∨
      (∃ A B p, Wp = Direct.mate p :: B ∧ Xp = A ++ [p] ∧ PlanarRows ((B ++ A) :: Rest)) ∨
      (∃ M p, Wp = [] ∧ Xp = Direct.mate p :: (M ++ [p]) ∧ PlanarRows (M :: Rest)) := by
  have hmap : (((Wp ++ Xp) :: Rest).map fun r => (r,())).map Prod.fst = (Wp ++ Xp) :: Rest := by
    simp [Function.comp_def]
  have plane' : PlanarRows ((((Wp ++ Xp) :: Rest).map fun r => (r,())).map Prod.fst) := by rw [hmap]; exact plane
  have hflat : (((Wp ++ Xp) :: Rest).map fun r => (r,())).flatMap Prod.fst = ((Wp ++ Xp) :: Rest).flatten := by
    simp [List.flatMap,Function.comp_def]
  have nd' : ((((Wp ++ Xp) :: Rest).map fun r => (r,())).flatMap Prod.fst).Nodup := by rw [hflat]; exact nd
  have memRow : ∀ z ∈ ((Wp ++ Xp) :: Rest).map (fun r => (r,())), z.1 ∈ (Wp ++ Xp) :: Rest := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact hr
  have hf : fuseSplit (((Wp ++ Xp) :: Rest).map fun r => (r,())) = none := by
    cases hs : fuseSplit (((Wp ++ Xp) :: Rest).map fun r => (r,())) with
    | none => rfl
    | some q =>
      exfalso
      obtain ⟨p,x,y,rest⟩ := q
      obtain ⟨perm,hp,hq⟩ := fuseSplit_spec hs
      have hx := memRow x (perm.symm.subset List.mem_cons_self)
      exact not_mem_rest nd' perm (loops x.1 hx p hp) y List.mem_cons_self hq
  have ndV : (Wp ++ Xp).Nodup := by
    have := nd
    simp only [List.flatten_cons] at this
    exact (List.nodup_append.mp this).1
  cases hc : capSplit (((Wp ++ Xp) :: Rest).map fun r => (r,())) with
  | none =>
    left
    have := PlanarRows.progress plane' nd' hf hc
    rwa [hflat] at this
  | some q =>
    right
    obtain ⟨p,x,rest⟩ := q
    obtain ⟨perm,hp,adj⟩ := capSplit_spec hc
    have hx := memRow x (perm.symm.subset List.mem_cons_self)
    have xV : x = (Wp ++ Xp,()) := by
      rcases List.mem_cons.mp hx with h1 | h1
      · exact Prod.ext h1 rfl
      · exact absurd adj (by rw [restAdj x.1 h1 p hp]; simp)
    subst xV
    obtain ⟨R,hR⟩ := rotate_of_adjacentIn hp adj
    have pr := PlanarRows.cap plane' hc hR
    have restPerm : (Rest.map fun r => (r,())).Perm rest := by
      have h1 := perm
      simp only [List.map_cons] at h1
      exact h1.cons_inv
    have prR : PlanarRows (R :: Rest) := by
      refine pr.perm' (List.Perm.cons R ?_)
      have := (restPerm.map Prod.fst).symm
      simpa [Function.comp_def] using this
    have hpV : p ∈ Wp ++ Xp := hp
    have hR' : (Wp ++ Xp).rotate ((Wp ++ Xp).idxOf p) = p :: Direct.mate p :: R := hR
    rcases cyc_next hpV hR' with ⟨A,B,hL⟩ | hL
    · rcases append_eq_split hL with ⟨B',hW⟩ | ⟨A',hX⟩ | ⟨hW,hX⟩
      · exact absurd hW (lineW A B' p)
      · exact absurd hX (lineX A' B p)
      · left
        refine ⟨A,B,p,hW,hX,?_⟩
        have hrot : (Wp ++ Xp).rotate A.length = p :: Direct.mate p :: (B ++ A) := by
          rw [hL,List.rotate_append_length_eq]; simp
        have e := rotate_idxOf_of_rotate ndV hrot
        rw [hR'] at e
        simp only [List.cons.injEq,true_and] at e
        rw [e] at prR
        have := prR.rotateHead B.length
        rwa [List.rotate_append_length_eq] at this
    · rcases Wp with _ | ⟨w,Wb⟩
      · right; right
        exact ⟨R,p,rfl,by simpa using hL,prR⟩
      · rcases List.eq_nil_or_concat Xp with hXn | ⟨Xa,xl,hXa⟩
        · exfalso
          subst hXn
          have hpW : p ∈ w :: Wb := by simpa using hpV
          exact absurd (wx p hpW) (by simp)
        · right; left
          subst hXa
          simp only [List.concat_eq_append,List.cons_append,List.cons.injEq] at hL
          obtain ⟨hw,hL⟩ := hL
          have h2 : (Wb ++ Xa) ++ [xl] = R ++ [p] := by rw [List.append_assoc]; exact hL
          obtain ⟨h3,h4⟩ := List.append_inj' h2 rfl
          have h4' : xl = p := by simpa using h4
          subst h4'
          refine ⟨Xa,Wb,xl,by rw [hw],List.concat_eq_append ..,?_⟩
          rw [h3]; exact prR

/-- **Peeling a split row**: plane closed rows `(Wp ++ Xp) :: Rest` all of whose edges are loops, with no adjacent loop
in `Rest`, no consecutive loop in the lines `Wp` and `Xp`, and the ports of `Wp` the other ends of ports of `Xp`: `Xp`
reads the other ends of `Wp` in reverse order and `Rest` has no ports. -/
theorem peel_split (n : ℕ) : ∀ (Wp Xp : List (ℕ × Bool)) (Rest : List (List (ℕ × Bool))), (Wp ++ Xp).length ≤ n →
    PlanarRows ((Wp ++ Xp) :: Rest) → ((Wp ++ Xp) :: Rest).flatten.Nodup →
    (∀ r ∈ (Wp ++ Xp) :: Rest, ∀ q ∈ r, Direct.mate q ∈ r) →
    (∀ r ∈ Rest, ∀ q ∈ r, adjacentIn r q = false) → RowLineFree Wp → RowLineFree Xp →
    (∀ q ∈ Wp, Direct.mate q ∈ Xp) → Xp = (Wp.map Direct.mate).reverse ∧ Rest.flatten = [] := by
  induction n with
  | zero =>
    intro Wp Xp Rest hn plane nd loops restAdj lineW lineX wx
    rcases peel_split_step plane nd loops restAdj lineW lineX wx with h | ⟨A,B,p,hW,-,-⟩ | ⟨A,B,p,hW,-,-⟩ |
      ⟨M,p,-,hX,-⟩
    · simp only [List.flatten_cons,List.append_eq_nil_iff] at h
      obtain ⟨⟨rfl,rfl⟩,hR⟩ := h
      exact ⟨rfl,hR⟩
    · rw [hW] at hn; simp at hn
    · rw [hW] at hn; simp at hn
    · rw [hX] at hn; simp at hn
  | succ k ih =>
    intro Wp Xp Rest hn plane nd loops restAdj lineW lineX wx
    have ndV : (Wp ++ Xp).Nodup := by
      have := nd
      simp only [List.flatten_cons] at this
      exact (List.nodup_append.mp this).1
    rcases peel_split_step plane nd loops restAdj lineW lineX wx with h | ⟨A,B,p,hW,hX,planeAB⟩ |
      ⟨A,B,p,hW,hX,planeBA⟩ | ⟨M,p,hW,hX,planeM⟩
    · simp only [List.flatten_cons,List.append_eq_nil_iff] at h
      obtain ⟨⟨rfl,rfl⟩,hR⟩ := h
      exact ⟨rfl,hR⟩
    · subst hW hX
      have hV : ((A ++ [p]) ++ (Direct.mate p :: B)).Perm (p :: Direct.mate p :: (A ++ B)) := by
        rw [List.append_assoc,List.singleton_append]
        exact List.perm_middle.trans (List.Perm.cons p List.perm_middle)
      obtain ⟨ndAB,loopsAB⟩ := closed_remove hV nd loops
      have pA : p ∉ A := by
        intro h
        have := (List.nodup_append.mp ndV).1
        exact (List.nodup_append.mp this).2.2 p h p (List.mem_singleton_self p) rfl
      have wxAB : ∀ q ∈ A, Direct.mate q ∈ B := by
        intro q hq
        rcases List.mem_cons.mp (wx q (List.mem_append_left _ hq)) with h1 | h1
        · exfalso
          have : q = p := by rw [← mate_mate_port q,h1,mate_mate_port]
          exact pA (this ▸ hq)
        · exact h1
      obtain ⟨h1,h2⟩ := ih A B Rest (by simp at hn ⊢; omega) planeAB ndAB loopsAB restAdj
        (fun A1 B1 q e => lineW A1 (B1 ++ [p]) q (by rw [e]; simp))
        (fun A1 B1 q e => lineX (Direct.mate p :: A1) B1 q (by rw [e]; simp)) wxAB
      refine ⟨?_,h2⟩
      rw [h1]; simp
    · subst hW hX
      have hV : ((Direct.mate p :: B) ++ (A ++ [p])).Perm (p :: Direct.mate p :: (B ++ A)) := by
        have e : (Direct.mate p :: B) ++ (A ++ [p]) = Direct.mate p :: ((B ++ A) ++ [p]) := by simp
        rw [e]
        exact (List.Perm.cons _ (List.perm_append_singleton _ _)).trans (List.Perm.swap _ _ _)
      obtain ⟨ndBA,loopsBA⟩ := closed_remove hV nd loops
      have mB : Direct.mate p ∉ B := (List.nodup_cons.mp (List.nodup_append.mp ndV).1).1
      have wxBA : ∀ q ∈ B, Direct.mate q ∈ A := by
        intro q hq
        have h0 := wx q (List.mem_cons_of_mem _ hq)
        rcases List.mem_append.mp h0 with h1 | h1
        · exact h1
        · exfalso
          have : q = Direct.mate p := by rw [← mate_mate_port q,List.mem_singleton.mp h1]
          exact mB (this ▸ hq)
      obtain ⟨h1,h2⟩ := ih B A Rest (by simp at hn ⊢; omega) planeBA ndBA loopsBA restAdj
        (fun A1 B1 q e => lineW (Direct.mate p :: A1) B1 q (by rw [e]; simp))
        (fun A1 B1 q e => lineX A1 (B1 ++ [p]) q (by rw [e]; simp)) wxBA
      refine ⟨?_,h2⟩
      rw [h1]; simp [mate_mate_port]
    · subst hW hX
      have hV : ([] ++ Direct.mate p :: (M ++ [p])).Perm (p :: Direct.mate p :: M) := by
        rw [List.nil_append]
        exact (List.Perm.cons _ (List.perm_append_singleton _ _)).trans (List.Perm.swap _ _ _)
      obtain ⟨ndM,loopsM⟩ := closed_remove hV nd loops
      obtain ⟨h1,_⟩ := ih [] M Rest (by simp at hn ⊢; omega) (by simpa using planeM) (by simpa using ndM)
        (by simpa using loopsM) restAdj (fun A1 B1 q e => by simp at e)
        (fun A1 B1 q e => lineX (Direct.mate p :: A1) (B1 ++ [p]) q (by rw [e]; simp)) (by simp)
      exfalso
      simp only [List.map_nil,List.reverse_nil] at h1
      subst h1
      exact lineX [] [] (Direct.mate p) (by simp [mate_mate_port])

end Cyclic

section Rows

/-- Plane rows stay plane without an empty last row. -/
theorem PlanarRows.drop_nil {rows : List (List (ℕ × Bool))} (h : PlanarRows (rows ++ [[]])) : PlanarRows rows := by
  obtain ⟨code,port,plane,inj,pair,inRange,hr⟩ := h
  refine ⟨code,port,plane,inj,pair,fun r hr' q hq => inRange r (List.mem_append_left _ hr') q hq,?_⟩
  have e : (rows ++ [[]]).map (dartsOf port) = rows.map (dartsOf port) ++ [[]] := by simp [dartsOf]
  rw [e] at hr
  exact ⟨by simpa using hr.nodup,fun d => by simpa using hr.covers d,fun row hrow d hd =>
    hr.follows row (List.mem_append_left _ hrow) d hd⟩

/-- Two rows linked by a ribbon: a port of the first has its other end in the second. -/
def RowLinked (x y : List (ℕ × Bool)) : Prop := ∃ p ∈ x, Direct.mate p ∈ y

/-- **The boundary ports lie in one piece** (for Lemma 14.13): any two of them lie in rows of the
list joined by a chain of
rows of the list, each linked to the next by a ribbon. -/
def RowsJoined (rows : List (List (ℕ × Bool))) (Bd : List (ℕ × Bool)) : Prop :=
  ∀ q ∈ Bd, ∀ q' ∈ Bd, ∃ x ∈ rows, ∃ y ∈ rows, q ∈ x ∧ q' ∈ y ∧
    Relation.ReflTransGen (fun a c => a ∈ rows ∧ c ∈ rows ∧ RowLinked a c) x y

/-- Boundary ports at one row lie in one piece. -/
theorem rowsJoined_of_row {rows : List (List (ℕ × Bool))} {Bd : List (ℕ × Bool)} {x : List (ℕ × Bool)}
    (hx : x ∈ rows) (h : ∀ q ∈ Bd, q ∈ x) : RowsJoined rows Bd :=
  fun q hq q' hq' => ⟨x,hx,x,hx,h q hq,h q' hq',Relation.ReflTransGen.refl⟩

/-- A port of rows without repeated ports lies in one row. -/
theorem row_eq_of_mem : ∀ {rows : List (List (ℕ × Bool))}, rows.flatten.Nodup → ∀ {x y : List (ℕ × Bool)},
    x ∈ rows → y ∈ rows → ∀ {q : ℕ × Bool}, q ∈ x → q ∈ y → x = y
  | [], _, _, _, hx, _, _, _, _ => absurd hx (by simp)
  | r :: rs, nd, x, y, hx, hy, q, hqx, hqy => by
    simp only [List.flatten_cons] at nd
    obtain ⟨ndr,ndrs,disj⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd rfl (disj q hqx q (List.mem_flatten.mpr ⟨y,hy',hqy⟩))
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl (disj q hqy q (List.mem_flatten.mpr ⟨x,hx',hqx⟩))
      · exact row_eq_of_mem ndrs hx' hy' hqx hqy

/-- **Pieces under a map of the rows**: a map of the rows into new rows that keeps the boundary ports and sends linked
rows to one row or to linked rows keeps the boundary ports in one piece. -/
theorem RowsJoined.map {rows rows' : List (List (ℕ × Bool))} {Bd : List (ℕ × Bool)}
    (f : List (ℕ × Bool) → List (ℕ × Bool)) (into : ∀ r ∈ rows, f r ∈ rows')
    (keep : ∀ q ∈ Bd, ∀ r ∈ rows, q ∈ r → q ∈ f r)
    (link : ∀ a ∈ rows, ∀ c ∈ rows, RowLinked a c → f a = f c ∨ RowLinked (f a) (f c))
    (j : RowsJoined rows Bd) : RowsJoined rows' Bd := by
  have lift : ∀ {a c : List (ℕ × Bool)},
      Relation.ReflTransGen (fun a c => a ∈ rows ∧ c ∈ rows ∧ RowLinked a c) a c →
        Relation.ReflTransGen (fun a c => a ∈ rows' ∧ c ∈ rows' ∧ RowLinked a c) (f a) (f c) := by
    intro a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih =>
      obtain ⟨hb,hc,hl⟩ := step
      rcases link _ hb _ hc hl with e | hl'
      · rw [← e]; exact ih
      · exact Relation.ReflTransGen.tail ih ⟨into _ hb,into _ hc,hl'⟩
  intro q hq q' hq'
  obtain ⟨x,hx,y,hy,hqx,hqy,chain⟩ := j q hq q' hq'
  exact ⟨f x,into x hx,f y,into y hy,keep q hq x hx hqx,keep q' hq' y hy hqy,lift chain⟩

end Rows

section Nodes

variable {S' : Type}

/-- A port of a row other than a given port lies in the row rotated to start after it. -/
theorem mem_rotPart {x : List (ℕ × Bool)} {p q : ℕ × Bool} (hp : p ∈ x) (hq : q ∈ x) (hne : q ≠ p) :
    q ∈ x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p) := by
  have h := (List.rotate_perm x (x.idxOf p)).symm.subset hq
  rw [rotate_idxOf hp] at h
  rcases List.mem_cons.mp h with h1 | h1
  · exact absurd h1 hne
  · exact h1

/-- **A fusion keeps the boundary ports in one piece**, when it is along an internal ribbon. -/
theorem RowsJoined.fuse {nodes : List (List (ℕ × Bool) × S')} {Bd : List (ℕ × Bool)}
    (nd : (nodes.flatMap Prod.fst).Nodup) {p : ℕ × Bool} {x y : List (ℕ × Bool) × S'}
    {rest : List (List (ℕ × Bool) × S')} (hs : fuseSplit nodes = some (p,x,y,rest))
    (bOut : ∀ q ∈ Bd, q ≠ p ∧ q ≠ Direct.mate p) (j : RowsJoined (nodes.map Prod.fst) Bd) :
    RowsJoined (((y.1.drop (y.1.idxOf (Direct.mate p) + 1) ++ y.1.take (y.1.idxOf (Direct.mate p))) ++
      (x.1.drop (x.1.idxOf p + 1) ++ x.1.take (x.1.idxOf p))) :: rest.map Prod.fst) Bd := by
  classical
  obtain ⟨perm,hp,hq⟩ := fuseSplit_spec hs
  have ndR : (nodes.map Prod.fst).flatten.Nodup := by simpa [List.flatMap] using nd
  have permR : (nodes.map Prod.fst).Perm (x.1 :: y.1 :: rest.map Prod.fst) := by simpa using perm.map Prod.fst
  have hxR : x.1 ∈ nodes.map Prod.fst := permR.symm.subset List.mem_cons_self
  have hyR : y.1 ∈ nodes.map Prod.fst := permR.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  set z := (y.1.drop (y.1.idxOf (Direct.mate p) + 1) ++ y.1.take (y.1.idxOf (Direct.mate p))) ++
    (x.1.drop (x.1.idxOf p + 1) ++ x.1.take (x.1.idxOf p)) with hz
  have memF : ∀ r ∈ nodes.map Prod.fst, ∀ q ∈ r, q ≠ p → q ≠ Direct.mate p →
      q ∈ (if r = x.1 ∨ r = y.1 then z else r) := by
    intro r _ q hqr hp' hm'
    by_cases h1 : r = x.1
    · simp only [h1,true_or,ite_true]
      rw [h1] at hqr
      exact List.mem_append_right _ (mem_rotPart hp hqr hp')
    · by_cases h2 : r = y.1
      · simp only [h2,or_true,ite_true]
        rw [h2] at hqr
        exact List.mem_append_left _ (mem_rotPart hq hqr hm')
      · simp only [h1,h2,or_self,ite_false]
        exact hqr
  refine RowsJoined.map (fun r => if r = x.1 ∨ r = y.1 then z else r) ?_
    (fun q hq r hr hqr => memF r hr q hqr (bOut q hq).1 (bOut q hq).2) ?_ j
  · intro r hr
    by_cases h : r = x.1 ∨ r = y.1
    · simp only [h,ite_true]
      exact List.mem_cons_self
    · simp only [h,ite_false]
      have := permR.subset hr
      simp only [List.mem_cons] at this
      rcases this with h1 | h1 | h1
      · exact absurd (Or.inl h1) h
      · exact absurd (Or.inr h1) h
      · exact List.mem_cons_of_mem _ h1
  · intro a ha c hc hl
    obtain ⟨s,hs',hms⟩ := hl
    by_cases e1 : s = p
    · subst e1
      have ha' : a = x.1 := row_eq_of_mem ndR ha hxR hs' hp
      have hc' : c = y.1 := row_eq_of_mem ndR hc hyR hms hq
      left
      simp [ha',hc']
    · by_cases e2 : s = Direct.mate p
      · subst e2
        have ha' : a = y.1 := row_eq_of_mem ndR ha hyR hs' hq
        have hc' : c = x.1 := row_eq_of_mem ndR hc hxR hms (by rw [mate_mate_port]; exact hp)
        left
        simp [ha',hc']
      · right
        refine ⟨s,memF a ha s hs' e1 e2,memF c hc _ hms (fun h => e2 (by rw [← mate_mate_port s,h]))
          (fun h => e1 (by rw [← mate_mate_port s,h,mate_mate_port]))⟩

/-- **A cap keeps the boundary ports in one piece**, when it is of an internal ribbon. -/
theorem RowsJoined.cap {nodes : List (List (ℕ × Bool) × S')} {Bd : List (ℕ × Bool)}
    (nd : (nodes.flatMap Prod.fst).Nodup) {p : ℕ × Bool} {x : List (ℕ × Bool) × S'}
    {rest : List (List (ℕ × Bool) × S')} (hs : capSplit nodes = some (p,x,rest)) {R : List (ℕ × Bool)}
    (hR : x.1.rotate (x.1.idxOf p) = p :: Direct.mate p :: R)
    (bOut : ∀ q ∈ Bd, q ≠ p ∧ q ≠ Direct.mate p) (j : RowsJoined (nodes.map Prod.fst) Bd) :
    RowsJoined (R :: rest.map Prod.fst) Bd := by
  classical
  obtain ⟨perm,hp,_⟩ := capSplit_spec hs
  have ndR : (nodes.map Prod.fst).flatten.Nodup := by simpa [List.flatMap] using nd
  have permR : (nodes.map Prod.fst).Perm (x.1 :: rest.map Prod.fst) := by simpa using perm.map Prod.fst
  have hxR : x.1 ∈ nodes.map Prod.fst := permR.symm.subset List.mem_cons_self
  have hmx : Direct.mate p ∈ x.1 := (List.rotate_perm x.1 (x.1.idxOf p)).subset (by rw [hR]; simp)
  have memF : ∀ r ∈ nodes.map Prod.fst, ∀ q ∈ r, q ≠ p → q ≠ Direct.mate p →
      q ∈ (if r = x.1 then R else r) := by
    intro r _ q hqr hp' hm'
    by_cases h1 : r = x.1
    · simp only [h1,ite_true]
      rw [h1] at hqr
      have h := (List.rotate_perm x.1 (x.1.idxOf p)).symm.subset hqr
      rw [hR] at h
      rcases List.mem_cons.mp h with h2 | h2
      · exact absurd h2 hp'
      rcases List.mem_cons.mp h2 with h3 | h3
      · exact absurd h3 hm'
      · exact h3
    · simp only [h1,ite_false]
      exact hqr
  refine RowsJoined.map (fun r => if r = x.1 then R else r) ?_
    (fun q hq r hr hqr => memF r hr q hqr (bOut q hq).1 (bOut q hq).2) ?_ j
  · intro r hr
    by_cases h : r = x.1
    · simp only [h,ite_true]
      exact List.mem_cons_self
    · simp only [h,ite_false]
      rcases List.mem_cons.mp (permR.subset hr) with h1 | h1
      · exact absurd h1 h
      · exact List.mem_cons_of_mem _ h1
  · intro a ha c hc hl
    obtain ⟨s,hs',hms⟩ := hl
    by_cases e1 : s = p
    · subst e1
      have ha' : a = x.1 := row_eq_of_mem ndR ha hxR hs' hp
      have hc' : c = x.1 := row_eq_of_mem ndR hc hxR hms hmx
      left
      simp [ha',hc']
    · by_cases e2 : s = Direct.mate p
      · subst e2
        have ha' : a = x.1 := row_eq_of_mem ndR ha hxR hs' hmx
        have hc' : c = x.1 := row_eq_of_mem ndR hc hxR hms (by rw [mate_mate_port]; exact hp)
        left
        simp [ha',hc']
      · right
        refine ⟨s,memF a ha s hs' e1 e2,memF c hc _ hms (fun h => e2 (by rw [← mate_mate_port s,h]))
          (fun h => e1 (by rw [← mate_mate_port s,h,mate_mate_port]))⟩

/-- **Without a fusion the boundary ports of one piece lie at one node.** -/
theorem RowsJoined.one {nodes : List (List (ℕ × Bool) × S')} {Bd : List (ℕ × Bool)}
    (j : RowsJoined (nodes.map Prod.fst) Bd) (nd : (nodes.flatMap Prod.fst).Nodup) (hf : fuseSplit nodes = none)
    {b : ℕ × Bool} (hb : b ∈ Bd) : ∃ x0 ∈ nodes, ∀ q ∈ Bd, q ∈ x0.1 := by
  classical
  have ndR : (nodes.map Prod.fst).flatten.Nodup := by simpa [List.flatMap] using nd
  have same : ∀ a ∈ nodes.map Prod.fst, ∀ c ∈ nodes.map Prod.fst, RowLinked a c → a = c := by
    intro a ha c hc hl
    obtain ⟨s,hs,hms⟩ := hl
    obtain ⟨za,hza,rfl⟩ := List.mem_map.mp ha
    obtain ⟨zc,hzc,rfl⟩ := List.mem_map.mp hc
    by_cases e : za = zc
    · rw [e]
    · exfalso
      have h1 := List.perm_cons_erase hza
      have h2 := List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm e)).mpr hzc)
      exact fuseSplit_none hf nd (h1.trans (h2.cons za)) hs hms
  have chainEq : ∀ {a c : List (ℕ × Bool)}, Relation.ReflTransGen
      (fun a c => a ∈ nodes.map Prod.fst ∧ c ∈ nodes.map Prod.fst ∧ RowLinked a c) a c → a = c := by
    intro a c h
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (same _ step.1 _ step.2.1 step.2.2)
  obtain ⟨x,hx,_,_,hbx,_,_⟩ := j b hb b hb
  obtain ⟨x0,hx0,rfl⟩ := List.mem_map.mp hx
  refine ⟨x0,hx0,fun q hq => ?_⟩
  obtain ⟨x',hx',y',_,hbx',hqy',chain⟩ := j b hb q hq
  have e1 : x' = x0.1 := row_eq_of_mem ndR hx' hx hbx' hbx
  rw [← chainEq chain,e1] at hqy'
  exact hqy'

open Classical in
/-- The ports of nodes all of whose rows but one are empty are the ports of that one. -/
theorem flatMap_eq_of_rest_nil : ∀ {nodes : List (List (ℕ × Bool) × S')} {x0 : List (ℕ × Bool) × S'},
    x0 ∈ nodes → (∀ z ∈ nodes.erase x0, z.1 = []) → nodes.flatMap Prod.fst = x0.1
  | [], _, h, _ => absurd h (by simp)
  | z :: zs, x0, h, hr => by
    classical
    by_cases e : z = x0
    · subst e
      rw [List.erase_cons_head] at hr
      have : zs.flatMap Prod.fst = [] := List.flatMap_eq_nil_iff.mpr hr
      simp [this]
    · rw [List.erase_cons_tail (by simp [e])] at hr
      have hz : z.1 = [] := hr z List.mem_cons_self
      have hx0 : x0 ∈ zs := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      rw [List.flatMap_cons,hz,List.nil_append]
      exact flatMap_eq_of_rest_nil hx0 fun w hw => hr w (List.mem_cons_of_mem _ hw)

/-- **The ports of a stuck disk read the boundary in order** (Section 14): for plane rows of a disk with the
boundary ports `Bd` in one piece, closed by the outer row reading their other ends in reverse order, when no fusion
and no
cap applies, the ports of the nodes, read from the first boundary port, are the boundary ports in order. -/
theorem PlanarRows.rowProgress {nodes : List (List (ℕ × Bool) × S')} {Bd : List (ℕ × Bool)}
    (plane : PlanarRows (nodes.map Prod.fst ++ [(Bd.map Direct.mate).reverse]))
    (nd : (nodes.flatMap Prod.fst ++ (Bd.map Direct.mate).reverse).Nodup)
    (closed : ∀ q ∈ nodes.flatMap Prod.fst, q ∉ Bd → Direct.mate q ∈ nodes.flatMap Prod.fst)
    (bdNd : Bd.Nodup) (j : RowsJoined (nodes.map Prod.fst) Bd)
    (hf : fuseSplit nodes = none) (hc : capSplit nodes = none) :
    (nodes.flatMap Prod.fst).rotate ((nodes.flatMap Prod.fst).idxOf (Bd.headD (0,false))) = Bd := by
  classical
  have ndN : (nodes.flatMap Prod.fst).Nodup := (List.nodup_append.mp nd).1
  rcases Bd with _ | ⟨b,Bt⟩
  · have planeN : PlanarRows (nodes.map Prod.fst) := PlanarRows.drop_nil (by simpa using plane)
    rw [PlanarRows.progress planeN ndN hf hc]
    rfl
  obtain ⟨x0,hx0,hBx⟩ := j.one ndN hf (List.mem_cons_self (a := b) (l := Bt))
  have hbx : b ∈ x0.1 := hBx b List.mem_cons_self
  have bBt : b ∉ Bt := (List.nodup_cons.mp bdNd).1
  set W := ((b :: Bt).map Direct.mate).reverse with hW
  set A := (Bt.map Direct.mate).reverse with hA
  have WA : W = A ++ [Direct.mate b] := by simp [hW,hA]
  have disj : ∀ q ∈ nodes.flatMap Prod.fst, q ∉ W := fun q hq hqW =>
    List.disjoint_of_nodup_append nd hq hqW
  have ndW : W.Nodup := (List.nodup_append.mp nd).2.1
  have hmb : Direct.mate b ∈ W := by rw [WA]; simp
  have perm := List.perm_cons_erase hx0
  -- the outer row rotated after the other end of the first boundary port
  have hWrot : W.drop (W.idxOf (Direct.mate b) + 1) ++ W.take (W.idxOf (Direct.mate b)) = A := by
    have h1 : W.rotate A.length = Direct.mate b :: A := by rw [WA,List.rotate_append_length_eq]; rfl
    have h2 := rotate_idxOf_of_rotate ndW h1
    rw [rotate_idxOf hmb] at h2
    exact (List.cons.inj h2).2
  set Xp := x0.1.drop (x0.1.idxOf b + 1) ++ x0.1.take (x0.1.idxOf b) with hXp
  have rotX : x0.1.rotate (x0.1.idxOf b) = b :: Xp := rotate_idxOf hbx
  have x0Perm : x0.1.Perm (b :: Xp) := (List.rotate_perm _ _).symm.trans (by rw [rotX])
  -- the closed rows: the first boundary ribbon contracted
  have planeC : PlanarRows ((A ++ Xp) :: (nodes.erase x0).map Prod.fst) := by
    have hperm : (nodes.map Prod.fst ++ [W]).Perm (x0.1 :: W :: (nodes.erase x0).map Prod.fst) := by
      have h1 := (perm.map Prod.fst).append_right [W]
      refine h1.trans ?_
      simp only [List.map_cons,List.cons_append]
      exact List.Perm.cons _ List.perm_append_comm
    have h2 := (plane.perm' hperm).fuse_at hbx hmb
    rw [hWrot] at h2
    exact h2
  -- the ports and their other ends
  have allPerm : (nodes.flatMap Prod.fst ++ W).Perm
      (b :: Direct.mate b :: ((A ++ Xp) :: (nodes.erase x0).map Prod.fst).flatten) := by
    have h1 : (nodes.flatMap Prod.fst).Perm (x0.1 ++ (nodes.erase x0).flatMap Prod.fst) := by
      have := List.Perm.flatMap_right Prod.fst perm
      rwa [List.flatMap_cons] at this
    have RF : ((nodes.erase x0).map Prod.fst).flatten = (nodes.erase x0).flatMap Prod.fst := by
      simp [List.flatMap]
    have h2 : (nodes.flatMap Prod.fst ++ W).Perm
        ((b :: (Xp ++ (nodes.erase x0).flatMap Prod.fst)) ++ (A ++ [Direct.mate b])) := by
      rw [WA]
      exact (h1.trans (x0Perm.append_right _)).append_right _
    refine h2.trans ?_
    rw [List.flatten_cons,RF,List.cons_append]
    refine List.Perm.cons b ?_
    rw [← List.append_assoc]
    refine (List.perm_append_singleton _ _).trans (List.Perm.cons _ ?_)
    exact List.perm_append_comm.trans (List.Perm.of_eq (List.append_assoc _ _ _).symm)
  have ndC : ((A ++ Xp) :: (nodes.erase x0).map Prod.fst).flatten.Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (allPerm.nodup_iff.mp nd)).2).2
  have inPorts : ∀ z ∈ nodes, ∀ q ∈ z.1, q ∈ nodes.flatMap Prod.fst := fun z hz q hq =>
    List.mem_flatMap.mpr ⟨z,hz,hq⟩
  have sameNode : ∀ z ∈ nodes, ∀ q ∈ z.1, Direct.mate q ∈ nodes.flatMap Prod.fst → Direct.mate q ∈ z.1 := by
    intro z hz q hq hm
    obtain ⟨z',hz',hmz'⟩ := List.mem_flatMap.mp hm
    by_cases e : z' = z
    · exact e ▸ hmz'
    · exfalso
      have h1 := List.perm_cons_erase hz
      have h2 := List.perm_cons_erase ((List.mem_erase_of_ne e).mpr hz')
      exact fuseSplit_none hf ndN (h1.trans (h2.cons z)) hq hmz'
  have restNode : ∀ r ∈ (nodes.erase x0).map Prod.fst, ∃ z ∈ nodes, z ∈ nodes.erase x0 ∧ r = z.1 := by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact ⟨z,List.erase_subset hz,hz,rfl⟩
  have mateA : ∀ q ∈ A, Direct.mate q ∈ Xp := by
    intro q hq
    simp only [hA,List.mem_reverse,List.mem_map] at hq
    obtain ⟨b',hb',rfl⟩ := hq
    rw [mate_mate_port]
    exact mem_rotPart hbx (hBx b' (List.mem_cons_of_mem _ hb')) (fun h => bBt (h ▸ hb'))
  have loopsC : ∀ r ∈ (A ++ Xp) :: (nodes.erase x0).map Prod.fst, ∀ q ∈ r, Direct.mate q ∈ r := by
    intro r hr q hq
    rcases List.mem_cons.mp hr with rfl | hr
    · rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_right _ (mateA q hq)
      · have hqx : q ∈ x0.1 := x0Perm.symm.subset (List.mem_cons_of_mem _ hq)
        have hqb : q ≠ b := fun e => (List.nodup_cons.mp (x0Perm.nodup_iff.mp
          (List.Nodup.sublist (by simpa [List.flatMap] using List.sublist_flatten_of_mem (List.mem_map_of_mem (f := Prod.fst) hx0)) ndN))).1 (e ▸ hq)
        by_cases hBd : q ∈ b :: Bt
        · have hqBt : q ∈ Bt := (List.mem_cons.mp hBd).resolve_left hqb
          refine List.mem_append_left _ ?_
          simp only [hA,List.mem_reverse,List.mem_map]
          exact ⟨q,hqBt,rfl⟩
        · have hm := sameNode x0 hx0 q hqx (closed q (inPorts x0 hx0 q hqx) hBd)
          refine List.mem_append_right _ (mem_rotPart hbx hm fun e => ?_)
          have : q = Direct.mate b := by rw [← mate_mate_port q,e]
          exact disj q (inPorts x0 hx0 q hqx) (this ▸ hmb)
    · obtain ⟨z,hz,hze,rfl⟩ := restNode r hr
      have hqB : q ∉ b :: Bt := fun hB => not_mem_rest ndN perm (hBx q hB) z hze hq
      exact sameNode z hz q hq (closed q (inPorts z hz q hq) hqB)
  have restAdjC : ∀ r ∈ (nodes.erase x0).map Prod.fst, ∀ q ∈ r, adjacentIn r q = false := by
    intro r hr q hq
    obtain ⟨z,hz,_,rfl⟩ := restNode r hr
    cases e : adjacentIn z.1 q with
    | false => rfl
    | true => exact absurd (capSplit_none hc ndN (List.perm_cons_erase hz) hq e) id
  have ndX : x0.1.Nodup := (List.Nodup.sublist (by simpa [List.flatMap] using List.sublist_flatten_of_mem (List.mem_map_of_mem (f := Prod.fst) hx0)) ndN)
  have lineX : RowLineFree Xp := by
    intro A' B' q e
    have h1 : x0.1.rotate (x0.1.idxOf b) = (b :: A') ++ q :: Direct.mate q :: B' := by rw [rotX,e]; rfl
    have adj := adjacentIn_of_consecutive ndX h1
    have hq : q ∈ x0.1 := (List.rotate_perm x0.1 (x0.1.idxOf b)).subset (by rw [h1]; simp)
    exact capSplit_none hc ndN perm hq adj
  have lineA : RowLineFree A := by
    intro A' B' q e
    have hqA : q ∈ A := by rw [e]; simp
    have hmA : Direct.mate q ∈ A := by rw [e]; simp
    simp only [hA,List.mem_reverse,List.mem_map] at hqA hmA
    obtain ⟨b1,hb1,rfl⟩ := hqA
    rw [mate_mate_port] at hmA
    obtain ⟨b2,hb2,e2⟩ := hmA
    have hb1x : b1 ∈ nodes.flatMap Prod.fst := inPorts x0 hx0 b1 (hBx b1 (List.mem_cons_of_mem _ hb1))
    exact disj b1 hb1x (by rw [← e2]; simp [hW,hb2])
  obtain ⟨hXeq,hRest⟩ := peel_split _ A Xp _ le_rfl planeC ndC loopsC restAdjC lineA lineX mateA
  have hXeq' : Xp = Bt := by
    rw [hXeq,hA,List.map_reverse,List.map_map]
    simp [Function.comp_def,mate_mate_port]
  have restNil : ∀ z ∈ nodes.erase x0, z.1 = [] := by
    intro z hz
    have := List.flatten_eq_nil_iff.mp hRest z.1 (List.mem_map_of_mem hz)
    exact this
  rw [flatMap_eq_of_rest_nil hx0 restNil]
  show x0.1.rotate (x0.1.idxOf b) = b :: Bt
  rw [rotX,hXeq']

end Nodes

end SymPlGH.Record.Direct
