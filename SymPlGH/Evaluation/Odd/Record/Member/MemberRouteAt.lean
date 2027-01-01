module

public import SymPlGH.Evaluation.Odd.Record.RouteLawsAt
public import SymPlGH.Evaluation.Odd.Record.ConvertCoordsAt
public import SymPlGH.Evaluation.Odd.Record.CheckEntriesAt
public import SymPlGH.Evaluation.Odd.Record.ColourSpanningAt
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRoute
public import SymPlGH.Evaluation.Odd.Record.NeutralElemLawsAt

/-!
# The coordinates of a cut member at the end of its routing, at a member

Lemma 15.24 (the stable placement and the routing on neutral lists; a reordered neutral list is used without
forming a reordered physical word; the adjacent exchanges).

At a member `C` of the phase calculation over an abstract action, with the cut of the member passing the ranges of the
letter algebras, for a member `m` of the canonical family on a word `U` of read pieces:

* `PhaseComp.memberJsAt`, `PhaseComp.memberAAt`, `PhaseComp.memberClAt`, `PhaseComp.memberZ₀At`,
  `PhaseComp.memberCoordsAt`: the exchanges of the routing of `m`, the words and the classes along it, the coordinates
  of the exponent product, and the coordinates carried to the end of the routing.
* `PhaseComp.member_route_coordsAt`: **the corner projection of the member has the coordinates `memberCoordsAt` over
  the flagged members of the chain of `U`**, for records of the routed words whose levels and flags hold.
* `PhaseComp.memberRouteAt`: **with the change of coordinates to a record of `U`** (`CChain.convertSpec`), the corner
  projection of the member has the converted coordinates over the flagged members of that record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

/-! ## Congruence of the chain in its maps -/

namespace CChain

variable {K : Type} [Field K] (d : ℕ) {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module K (M k)]

/-- The coordinates `zN` depend only on the transitions below level `k` and the units up to level
`k`. -/
theorem zN_congr {T T' : ∀ k, ℕ → M k →ₗ[K] M (k + 1)} {one one' : ∀ k, M k} (hist : List (Entry K)) :
    ∀ k, (∀ j < k, T j = T' j) → (∀ j ≤ k, one j = one' j) → ∀ c, zN d T one hist k c = zN d T' one' hist k c
  | 0, _, ho, c => by simp only [zN, ho 0 le_rfl]
  | k + 1, hT, ho, c => by
    simp only [zN]
    rw [ho (k + 1) le_rfl, hT k (Nat.lt_succ_self k),
      zN_congr hist k (fun j hj => hT j (Nat.lt_succ_of_lt hj)) (fun j hj => ho j (Nat.le_succ_of_le hj))]

/-- The level condition at `k` depends only on the transitions and units up to that level. -/
theorem levelOK_congr {T T' : ∀ k, ℕ → M k →ₗ[K] M (k + 1)} {one one' : ∀ k, M k} (hist : List (Entry K)) (k : ℕ)
    (hT : ∀ j ≤ k, T j = T' j) (ho : ∀ j ≤ k + 1, one j = one' j) :
    LevelOK d T one hist k ↔ LevelOK d T' one' hist k := by
  have hz1 := zN_congr d hist (k + 1) (fun j hj => hT j (Nat.lt_succ_iff.mp hj)) ho
  have hz0 := zN_congr d hist k (fun j hj => hT j hj.le) (fun j hj => ho j (Nat.le_succ_of_le hj))
  simp only [LevelOK, hz1, hz0, ho (k + 1) le_rfl, hT k le_rfl]

end CChain

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (nthIndexOf swappedRank classCount nthIndexOf_lt getElem_nthIndexOf swappedRank_lt
  canonicalOrd_nodup)
open VerShared (ueAt routePos routePos_eq_routeJs)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## The corner of the empty word and the corners truncated after a length -/

/-- A cut member from the empty word whose coordinates are those of the class average is the
identity. -/
alias corner_nil_eq_id := SymPlGH.Evaluation.Odd.Record.PhaseComp.cornerNil_eq_id

/-- The corners of the prefixes of a letter function, truncated to zero after the length `N`. -/
def truncC (N : ℕ) {a : ℕ → Fin V.pieces} (Dn : ∀ k, C.NMor [] (pfx a k)) : ∀ k, A.St (pfx a k) :=
  fun k => if k ≤ N then (Dn k).1 else 0

/-- Below the truncation level, the truncated chain agrees with the given one. -/
theorem truncC_of_le (N : ℕ) {a : ℕ → Fin V.pieces} (Dn : ∀ k, C.NMor [] (pfx a k)) {k : ℕ} (hk : k ≤ N) :
    truncC N Dn k = (Dn k).1 := by
  simp only [truncC, hk, ↓reduceIte]

/-- Below the truncation level, the elements of the truncated chain agree with those of the given
chain. -/
theorem elemT_truncC (N : ℕ) {a : ℕ → Fin V.pieces} (Dn : ∀ k, C.NMor [] (pfx a k))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) {k : ℕ} (hk : k + 1 ≤ N) :
    C.elemT a (truncC N Dn) xs k = C.elemT a (fun j => (Dn j).1) xs k := by
  funext g
  show C.projTen (truncC N Dn (k + 1)) (xs (a k) g) = C.projTen (Dn (k + 1)).1 (xs (a k) g)
  rw [truncC_of_le N Dn hk]

/-! ## The routing of a member of the canonical family -/

section Routing

variable {Cl : Type} [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}

omit [DecidableEq Cl] in
/-- The letters of the exponentiated colours are the exponentiated word. -/
theorem map_expColoursAt : ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
    (expColours gs ks).map letterOf = expWord gs ks
  | [], _ => by simp [expColours, expWord]
  | _ :: _, [] => by simp [expColours, expWord]
  | g :: gs, k :: ks => by
    simp only [expColours, expWord, List.map_append, map_expColoursAt gs ks]
    congr 1
    have hg : (List.ofFn g.colour).map letterOf = g.word := by
      rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get g.word]
      exact congrArg List.ofFn (funext g.colour_letter)
    induction k with
    | zero => rfl
    | succ k ih => simp only [VerificationData.repColours, VerShared.repWord, List.map_append, hg, ih]

/-- **The exchanges of the routing of a member of the canonical family** at the member, from its source positions. -/
def memberJsAt (gens : List (C.ColouredGen Cl letterOf)) {n : ℕ} (cls : Fin n → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) : List ℕ :=
  CombExt.routeJs (canonicalOrd gens cls nb)

section Counts

variable (gens : List (C.ColouredGen Cl letterOf)) (U : List (Fin V.pieces)) (cls : Fin U.length → Cl)
  (nb : (Fin gens.length → ℕ) × (Cl → Bool))
  (hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c)

include hc

omit hc in
/-- The canonical order has the length of the word `U`. -/
theorem length_canonicalOrdAt : (canonicalOrd gens cls nb).length = U.length := by
  simp [canonicalOrd]

/-- Every entry of the canonical order is a position of the exponentiated colours. -/
theorem canonicalOrd_ltAt : ∀ r ∈ canonicalOrd gens cls nb, r < (expColours gens (List.ofFn nb.1)).length := by
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact nthIndexOf_lt _ _ _ (by rw [hc]; exact swappedRank_lt cls nb.2 i)

/-- With exponents given by the counts, the exponentiated colours have the length of `U`. -/
theorem length_expColours_of_countsAt [Fintype Cl] :
    (expColours gens (List.ofFn nb.1)).length = U.length := by
  rw [← sum_count_eq_length (expColours gens (List.ofFn nb.1))]
  simp only [hc, classCount_eq_count]
  rw [sum_count_eq_length, List.length_ofFn]

/-- **The routing carries the classes of the exponent word to the class map of the target word.** -/
theorem swapsWord_memberJs_coloursAt [Fintype Cl] (c₀ : Cl) :
    CombExt.swapsWord (expColours gens (List.ofFn nb.1)) (memberJsAt gens cls nb) = List.ofFn cls := by
  rw [memberJsAt, CombExt.swapsWord_routeJs c₀ _ (canonicalOrd gens cls nb) _ rfl
    ((length_expColours_of_countsAt gens U cls nb hc).trans (length_canonicalOrdAt gens U cls nb).symm)
    (canonicalOrd_nodup cls nb.2 _ hc) (canonicalOrd_ltAt gens U cls nb hc), canonicalOrd, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  have hr : swappedRank cls nb.2 i < (expColours gens (List.ofFn nb.1)).count (cls i) := by
    rw [hc]
    exact swappedRank_lt cls nb.2 i
  rw [List.getD_eq_getElem _ _ (nthIndexOf_lt _ _ _ hr), getElem_nthIndexOf _ _ _ hr]

/-- **The routing carries the exponent word to the target word**, for a class map over the letters. -/
theorem swapsWord_memberJs_wordAt [Fintype Cl] (hcls : ∀ i, letterOf (cls i) = U.get i) (c₀ : Cl) :
    CombExt.swapsWord (expWord gens (List.ofFn nb.1)) (memberJsAt gens cls nb) = U := by
  rw [← map_expColoursAt gens (List.ofFn nb.1), ← CombExt.map_swapsWord,
    swapsWord_memberJs_coloursAt gens U cls nb hc c₀, List.map_ofFn]
  conv_rhs => rw [← List.ofFn_get U]
  exact congrArg List.ofFn (funext hcls)

/-- The routing positions of the canonical order are the member positions `memberJsAt`. -/
theorem routePos_eq_memberJsAt :
    routePos (V := V) (expWord gens (List.ofFn nb.1)) U (canonicalOrd gens cls nb) = memberJsAt gens cls nb :=
  routePos_eq_routeJs _ U _ (canonicalOrd_nodup cls nb.2 _ hc) (length_canonicalOrdAt gens U cls nb)

end Counts

omit [DecidableEq Cl] in
/-- **The letters of the word after `t` exchanges are the letters of its classes.** -/
theorem letterOf_routeLettersAt (gens : List (C.ColouredGen Cl letterOf)) (ks js : List ℕ) (c₀ : Cl) (t i : ℕ) :
    letterOf (CombExt.routeLetters (expColours gens ks) js c₀ t i) =
      CombExt.routeLetters (expWord gens ks) js (letterOf c₀) t i := by
  rw [CombExt.map_routeLetters letterOf, map_expColoursAt]

omit [DecidableEq Cl] in
/-- Every copied generator is one of the given generators. -/
theorem mem_copyListAt : ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ) (g : C.ColouredGen Cl letterOf),
    g ∈ copyList C gs ks → g ∈ gs
  | [], _, _, h => by simp [copyList, repSeq] at h
  | _ :: _, [], _, h => by simp [copyList, repSeq] at h
  | g' :: gs, k :: ks, g, h => by
    rcases List.mem_append.mp h with h | h
    · rw [(List.mem_replicate.mp h).2]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_copyListAt gs ks g h)

variable (C) in
/-- A generator of one letter with the zero state, padding the copies of a member beyond their number. -/
def padGenAt (c₀ : Cl) : C.ColouredGen Cl letterOf where
  word := [letterOf c₀]
  colour := fun _ => c₀
  colour_letter := fun ⟨0, _⟩ => rfl
  state := ⟨0, Submodule.zero_mem _⟩

/-- The letters after `t` exchanges of the routing of a member, the default letter being that of `c₀`. -/
abbrev memberAAt (gens : List (C.ColouredGen Cl letterOf)) {n : ℕ} (cls : Fin n → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (c₀ : Cl) : ℕ → ℕ → Fin V.pieces :=
  CombExt.routeLetters (expWord gens (List.ofFn nb.1)) (memberJsAt gens cls nb) (letterOf c₀)

/-- The classes after `t` exchanges of the routing of a member. -/
abbrev memberClAt (gens : List (C.ColouredGen Cl letterOf)) {n : ℕ} (cls : Fin n → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (c₀ : Cl) : ℕ → ℕ → Cl :=
  CombExt.routeLetters (expColours gens (List.ofFn nb.1)) (memberJsAt gens cls nb) c₀

/-- The copies of the generators of an exponent list, with the expansions `β` of their states. -/
def memberCopiesAt (gens : List (C.ColouredGen Cl letterOf)) (β : C.ColouredGen Cl letterOf → List L.K)
    (ks : List ℕ) : List (List ℕ × List L.K) :=
  (copyList C gens ks).map fun g => (g.word.map Fin.val, β g)

/-- **The coordinates of the exponent product** over the flagged members of the chain of the exponent word: the
coordinates of its copies (`CChain.copiesCoords`). -/
def memberZ₀At (d : ℕ) (hist₀ : List (CChain.Entry L.K)) (gens : List (C.ColouredGen Cl letterOf))
    (β : C.ColouredGen Cl letterOf → List L.K) (ks : List ℕ) : List L.K :=
  CChain.copiesCoords d hist₀ (fun i => ((memberCopiesAt gens β ks).getD i ([], [])).1.length)
    (fun i => ((memberCopiesAt gens β ks).getD i ([], [])).2) 0 [1] (memberCopiesAt gens β ks).length

/-- **The coordinates of a member at the end of its routing**: the coordinates of the exponent product carried along
the exchanges of the routing by the bounded exchanges (`CChain.transfers`), over the records `hist` of the routed
words. -/
def memberCoordsAt (d : ℕ) (ue : Fin V.pieces → List L.K)
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K) (gens : List (C.ColouredGen Cl letterOf)) {n : ℕ}
    (cls : Fin n → Cl) (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (c₀ : Cl)
    (β : C.ColouredGen Cl letterOf → List L.K) (hist : ℕ → List (CChain.Entry L.K)) (N : ℕ) : List L.K :=
  CChain.transfers d (fun t => V.ueAt ue (memberAAt gens cls nb c₀ t)) hist
    (fun t => Etab (memberAAt gens cls nb c₀ t ((memberJsAt gens cls nb).getD t 0))
      (memberAAt gens cls nb c₀ t ((memberJsAt gens cls nb).getD t 0 + 1)))
    (fun t => (memberJsAt gens cls nb).getD t 0) N (memberZ₀At d (hist 0) gens β (List.ofFn nb.1))
    (memberJsAt gens cls nb).length

end Routing

/-- **The exchange carries a corner to the corner of the exchanged class map**, for any word equal to the exchanged
word, on a word of read pieces. -/
theorem swapN_comp_corner_gen (w : List (Fin V.pieces)) (J : ℕ) (hJ : J + 1 < w.length) (hw : C.LiveWord w)
    {C' : Type} [DecidableEq C'] (cls : Fin w.length → C') (hcls : ∀ i j, cls i = cls j → w.get i = w.get j) :
    ∀ (w' : List (Fin V.pieces)) (_hw : CombExt.swapAt w J = w') (cls' : Fin w'.length → C')
      (_hcls' : ∀ (i : Fin w'.length) (k : Fin w.length), k.val = Equiv.swap J (J + 1) i.val → cls' i = cls k)
      (D : C.NMor [] w) (_hD : D.ω = opCoords w (V.classAverageOp w cls)) (D' : C.NMor [] w')
      (_hD' : D'.ω = opCoords w' (V.classAverageOp w' cls')), HEq ((C.swapN w J).comp D) D' := by
  intro w' hw'
  subst hw'
  intro cls' hcls' D hD D' hD'
  exact heq_of_eq (C.swapN_comp_corner w J hJ hw cls hcls cls' (fun i => hcls' i _ rfl) D hD D' hD')

/-! ## The coordinates of a member at the end of its routing -/

/-- **The coordinates of a member of the canonical family at the end of its routing** at the member
(Lemma 15.24). For generators of nonempty words whose states expand over the letter elements, take a
member `m` of a word
`U` of read pieces whose class counts agree. Its exponent product has the coordinates `memberZ₀At` over the flagged
members of the chain of the exponent word; the bounded exchanges along the routing carry them to `memberCoordsAt`, the
coordinates of the corner projection of the member over the flagged members of the chain of `U`. The records `hist` of
the routed words are those whose levels and flags hold (the facts of the folds of the combs of the routed words). -/
theorem member_route_coordsAt {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (hA : A.Laws) (hpass : C.CompPasses) {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (hxs : ∀ b g, A.IsOE [b] (xs b g))
    {d : ℕ} (hd : 0 < d) {ue : Fin V.pieces → List L.K} (hue : ∀ b, (ue b).length = d)
    (hU : ∀ b, A.mLetter xs ue b none = (NMor.unitWord C [b]).1)
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    (gens : List (C.ColouredGen Cl letterOf)) (c₀ : Cl) (hgens : ∀ g ∈ gens, g.word ≠ [])
    (β : C.ColouredGen Cl letterOf → List L.K) (hβ : ∀ g ∈ gens, (β g).length = d ^ (g.word.tail.length + 1))
    (hexp : ∀ g (hg : g ∈ gens), (castN C (CombExt.cons_headD_tail (letterOf c₀) (hgens g hg)) g.state).1 =
      ((CChain.idxs d (g.word.tail.length + 1)).map fun h =>
        (β g).getD (CChain.codeOf d h) 0 • A.rten1 xs (g.word.headD (letterOf c₀)) g.word.tail h).sum)
    (U : List (Fin V.pieces)) (hUlive : C.LiveWord U) (cls : Fin U.length → Cl)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (m : C.NMor [] U)
    (hm : canonicalPlacement C U cls gens nb = some m) {N : ℕ} (hN : (expWord gens (List.ofFn nb.1)).length = N)
    (hN0 : 0 < N) (Dn : ∀ t k, C.NMor [] (pfx (memberAAt gens cls nb c₀ t) k))
    (hD : ∀ t k, (Dn t k).ω = opCoords (pfx (memberAAt gens cls nb c₀ t) k)
      (V.classAverageOp (pfx (memberAAt gens cls nb c₀ t) k)
        (clsPfx (memberClAt gens cls nb c₀ t) (memberAAt gens cls nb c₀ t) k)))
    (hist : ℕ → List (CChain.Entry L.K))
    (hlev : ∀ t ≤ (memberJsAt gens cls nb).length, ∀ k < N,
      CChain.LevelOK d (C.elemT (memberAAt gens cls nb c₀ t) (fun k => (Dn t k).1) xs)
        (elemOne (memberAAt gens cls nb c₀ t) (fun k => (Dn t k).1)) (hist t) k)
    (hf : ∀ t < (memberJsAt gens cls nb).length, ∀ k < N, CChain.FlagsOK d (hist t) k)
    (hfin : U = pfx (memberAAt gens cls nb c₀ (memberJsAt gens cls nb).length) N) :
    (memberCoordsAt d ue Etab gens cls nb c₀ β hist N).length =
        CChain.nAt (hist (memberJsAt gens cls nb).length) N ∧
      C.cornerL (Dn (memberJsAt gens cls nb).length N).1 (A.castW hfin m.1) =
        ∑ c ∈ Finset.range (CChain.nAt (hist (memberJsAt gens cls nb).length) N),
          (memberCoordsAt d ue Etab gens cls nb c₀ β hist N).getD c 0 •
            CChain.zN d (C.elemT (memberAAt gens cls nb c₀ (memberJsAt gens cls nb).length)
                (fun k => (Dn (memberJsAt gens cls nb).length k).1) xs)
              (elemOne (memberAAt gens cls nb c₀ (memberJsAt gens cls nb).length)
                (fun k => (Dn (memberJsAt gens cls nb).length k).1))
              (hist (memberJsAt gens cls nb).length) N c := by
  classical
  subst hN
  obtain ⟨n, b⟩ := nb
  have hc : ∀ c, (expColours gens (List.ofFn n)).count c = classCount cls c := by
    have h := hm
    unfold canonicalPlacement at h
    simp only at h
    split_ifs at h with hcount
    exact hcount
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ, C.routeMor (expWord gens (List.ofFn n)) U (canonicalOrd gens cls (n, b)) = some φ ∧
      φ.comp (C.expState gens (List.ofFn n)) = m := by
    unfold canonicalPlacement at hm
    simp only [hc, implies_true, ↓reduceIte] at hm
    exact Option.map_eq_some_iff.mp hm
  have hjs := routePos_eq_memberJsAt gens U cls (n, b) hc
  have hlenC := length_expColours_of_countsAt gens U cls (n, b) hc
  have hlenW : (expWord gens (List.ofFn n)).length = U.length := by
    rw [← map_expColoursAt gens (List.ofFn n), List.length_map]
    exact hlenC
  have hlet : ∀ t i, letterOf (memberClAt gens cls (n, b) c₀ t i) = memberAAt gens cls (n, b) c₀ t i := fun t i =>
    letterOf_routeLettersAt gens (List.ofFn n) (memberJsAt gens cls (n, b)) c₀ t i
  have hcl : ∀ t i j, memberClAt gens cls (n, b) c₀ t i = memberClAt gens cls (n, b) c₀ t j →
      memberAAt gens cls (n, b) c₀ t i = memberAAt gens cls (n, b) c₀ t j := fun t i j h => by
    rw [← hlet, ← hlet, h]
  -- the routed words are words of read pieces
  have hW₀ : C.LiveWord (expWord gens (List.ofFn n)) := by
    have hperm := CombExt.swapsWord_perm (expWord gens (List.ofFn n)) (memberJsAt gens cls (n, b))
    rw [swapsWord_memberJs_wordAt gens U cls (n, b) hc hcls c₀] at hperm
    exact fun p hp => hUlive p (hperm.mem_iff.mpr hp)
  have hliveT : ∀ t, C.LiveWord (pfx (memberAAt gens cls (n, b) c₀ t) (expWord gens (List.ofFn n)).length) := by
    intro t
    rw [CombExt.pfx_routeLetters]
    exact liveWord_swapsWord hW₀ _
  -- the corners, truncated after the length of the words
  have Λ : ∀ t, C.AbsorbLaw (memberAAt gens cls (n, b) c₀ t)
      (truncC (expWord gens (List.ofFn n)).length (Dn t)) xs := fun t =>
    absorbLaw_comb hA hpass (hcl t) (Dn t) (hD t) (hliveT t) xs hxs
  have hD₀ : ∀ t, truncC (expWord gens (List.ofFn n)).length (Dn t) 0 = (NMor.id C []).1 := fun t => by
    rw [truncC_of_le _ _ (Nat.zero_le _)]
    exact congrArg Subtype.val (corner_nil_eq_id _ (Dn t 0) (hD t 0))
  have hpos : ∀ j ∈ memberJsAt gens cls (n, b), j + 1 < (expWord gens (List.ofFn n)).length := by
    have h := routePos_lt _ _ _ φ hφ
    rw [hjs] at h
    exact h
  have hT : ∀ t < (memberJsAt gens cls (n, b)).length, CombExt.swapAt (pfx (memberAAt gens cls (n, b) c₀ t)
      (expWord gens (List.ofFn n)).length) ((memberJsAt gens cls (n, b)).getD t 0) =
      pfx (memberAAt gens cls (n, b) c₀ (t + 1)) (expWord gens (List.ofFn n)).length := fun t ht =>
    CombExt.swapAt_routeLetters _ _ _ t ht
  have hjt : ∀ t < (memberJsAt gens cls (n, b)).length,
      (memberJsAt gens cls (n, b)).getD t 0 + 1 < (expWord gens (List.ofFn n)).length := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]
    exact hpos _ (List.getElem_mem ht)
  have hDsw : ∀ t (ht : t < (memberJsAt gens cls (n, b)).length),
      C.swapL (pfx (memberAAt gens cls (n, b) c₀ t) (expWord gens (List.ofFn n)).length)
        ((memberJsAt gens cls (n, b)).getD t 0) (hT t ht)
        (truncC (expWord gens (List.ofFn n)).length (Dn t) (expWord gens (List.ofFn n)).length) =
        truncC (expWord gens (List.ofFn n)).length (Dn (t + 1)) (expWord gens (List.ofFn n)).length := by
    intro t ht
    rw [truncC_of_le _ _ le_rfl, truncC_of_le _ _ le_rfl]
    refine swapL_val_of_heq _ _ (hT t ht) ?_
    refine swapN_comp_corner_gen _ _ (by rw [length_pfx]; exact hjt t ht) (hliveT t) _
      (clsPfx_refines _ _ (hcl t) _) _ (hT t ht) _ ?_ _ (hD t _) _ (hD (t + 1) _)
    intro i k hk
    show memberClAt gens cls (n, b) c₀ (t + 1) i.val = memberClAt gens cls (n, b) c₀ t k.val
    rw [hk]
    show (CombExt.swapsWord (expColours gens (List.ofFn n)) ((memberJsAt gens cls (n, b)).take (t + 1))).getD i.val c₀ =
      (CombExt.swapsWord (expColours gens (List.ofFn n)) ((memberJsAt gens cls (n, b)).take t)).getD
        (Equiv.swap ((memberJsAt gens cls (n, b)).getD t 0) ((memberJsAt gens cls (n, b)).getD t 0 + 1) i.val) c₀
    rw [CombExt.swapsWord_take_succ _ _ t ht, CombExt.getD_swapAt c₀ _ _ (by
      rw [CombExt.length_swapsWord]
      exact lt_of_lt_of_eq (hjt t ht) (hlenW.trans hlenC.symm))]
  have hu : ∀ t < (memberJsAt gens cls (n, b)).length, ∀ k < (expWord gens (List.ofFn n)).length,
      CChain.UnitOK d (C.elemT (memberAAt gens cls (n, b) c₀ t) (truncC (expWord gens (List.ofFn n)).length (Dn t)) xs)
        (elemOne (memberAAt gens cls (n, b) c₀ t) (truncC (expWord gens (List.ofFn n)).length (Dn t)))
        (V.ueAt ue (memberAAt gens cls (n, b) c₀ t)) k := fun t _ k hk =>
    unitOK_of hU hue k (by
      rw [truncC_of_le (k := k + 1) _ _ hk, truncC_of_le (k := k) _ _ hk.le]
      exact corner_unit_law (hcl t) (Dn t) (hD t) k (liveWord_pfx_of_le (hliveT t) hk))
  have hlevT : ∀ t ≤ (memberJsAt gens cls (n, b)).length, ∀ k < (expWord gens (List.ofFn n)).length,
      CChain.LevelOK d (C.elemT (memberAAt gens cls (n, b) c₀ t) (truncC (expWord gens (List.ofFn n)).length (Dn t)) xs)
        (elemOne (memberAAt gens cls (n, b) c₀ t) (truncC (expWord gens (List.ofFn n)).length (Dn t))) (hist t) k :=
    fun t ht k hk => (CChain.levelOK_congr (T := C.elemT (memberAAt gens cls (n, b) c₀ t)
      (truncC (expWord gens (List.ofFn n)).length (Dn t)) xs)
      (T' := C.elemT (memberAAt gens cls (n, b) c₀ t) (fun k => (Dn t k).1) xs)
      (one := elemOne (memberAAt gens cls (n, b) c₀ t) (truncC (expWord gens (List.ofFn n)).length (Dn t)))
      (one' := elemOne (memberAAt gens cls (n, b) c₀ t) (fun k => (Dn t k).1)) d (hist t) k
      (fun j hj => elemT_truncC (expWord gens (List.ofFn n)).length (Dn t) xs (by omega))
      (fun j hj => truncC_of_le (expWord gens (List.ofFn n)).length (Dn t) (by omega))).mpr (hlev t ht k hk)
  have h0 : pfx (memberAAt gens cls (n, b) c₀ 0) (expWord gens (List.ofFn n)).length = expWord gens (List.ofFn n) := by
    rw [CombExt.pfx_routeLetters, List.take_zero]
    rfl
  have hn : pfx (memberAAt gens cls (n, b) c₀ (memberJsAt gens cls (n, b)).length) (expWord gens (List.ofFn n)).length =
      U := by
    rw [CombExt.pfx_routeLetters, List.take_length]
    exact swapsWord_memberJs_wordAt gens U cls (n, b) hc hcls c₀
  -- the copies of the exponent product
  set cs := copyList C gens (List.ofFn n) with hcs
  have hmem : ∀ g ∈ cs, g ∈ gens := fun g hg => mem_copyListAt gens (List.ofFn n) g hg
  have hWflat : expWord gens (List.ofFn n) = (cs.map ColouredGen.word).flatten := by
    rw [expWord_eq_flatMap, List.flatMap_def]
  have hcs0 : 0 < cs.length := by
    rcases Nat.eq_zero_or_pos cs.length with h | h
    · exfalso
      rw [List.length_eq_zero_iff] at h
      rw [hWflat, h] at hN0
      simp at hN0
    · exact h
  have hgi_lt : ∀ i (hi : i < cs.length), cs.getD i (padGenAt C c₀) = cs[i]'hi := fun i hi =>
    List.getD_eq_getElem _ _ hi
  have hgi_ge : ∀ i, cs.length ≤ i → cs.getD i (padGenAt C c₀) = padGenAt C c₀ := fun i hi =>
    List.getD_eq_default _ _ hi
  have hne : ∀ i, (cs.getD i (padGenAt C c₀)).word ≠ [] := fun i => by
    by_cases hi : i < cs.length
    · rw [hgi_lt i hi]
      exact hgens _ (hmem _ (List.getElem_mem hi))
    · rw [hgi_ge i (by omega)]
      exact List.cons_ne_nil _ _
  have hbw' : ∀ i, (cs.getD i (padGenAt C c₀)).word = (cs.getD i (padGenAt C c₀)).word.headD (letterOf c₀) ::
      (cs.getD i (padGenAt C c₀)).word.tail := fun i => CombExt.cons_headD_tail (letterOf c₀) (hne i)
  have hws_len : ∀ i < cs.length, (cs.getD i (padGenAt C c₀)).word.tail.length + 1 =
      ((cs.map ColouredGen.word).getD i []).length := fun i hi => by
    rw [List.getD_eq_getElem (cs.map ColouredGen.word) [] (by rw [List.length_map]; exact hi), List.getElem_map,
      ← hgi_lt i hi]
    conv_rhs => rw [hbw' i]
    rfl
  have hlvl_i : ∀ i ≤ cs.length, CChain.lvl (fun i => (cs.getD i (padGenAt C c₀)).word.tail.length + 1) 0 i =
      (((cs.map ColouredGen.word).take i).flatten).length := fun i hi =>
    CombExt.lvl_eq_length_flatten _ (cs.map ColouredGen.word) i (by rw [List.length_map]; exact hi)
      (fun j hj => hws_len j (by omega))
  have hlvl : CChain.lvl (fun i => (cs.getD i (padGenAt C c₀)).word.tail.length + 1) 0 cs.length =
      (expWord gens (List.ofFn n)).length := by
    rw [hlvl_i _ le_rfl, List.take_of_length_le (l := cs.map ColouredGen.word) (by rw [List.length_map]), ← hWflat]
  have hab : ∀ i t (ht : t < (cs.getD i (padGenAt C c₀)).word.tail.length + 1),
      memberAAt gens cls (n, b) c₀ 0
        (CChain.lvl (fun i => (cs.getD i (padGenAt C c₀)).word.tail.length + 1) 0 i + t) =
      ((cs.getD i (padGenAt C c₀)).word.headD (letterOf c₀) :: (cs.getD i (padGenAt C c₀)).word.tail)[t] := by
    intro i t ht
    rw [← List.getD_eq_getElem _ (letterOf c₀) ht, ← hbw' i]
    show (CombExt.swapsWord (expWord gens (List.ofFn n)) ((memberJsAt gens cls (n, b)).take 0)).getD _
      (letterOf c₀) = _
    rw [List.take_zero]
    change (expWord gens (List.ofFn n)).getD _ (letterOf c₀) = _
    by_cases hi : i < cs.length
    · have hi' : i < (cs.map ColouredGen.word).length := by
        rw [List.length_map]
        exact hi
      have hl : (cs.getD i (padGenAt C c₀)).word.length = (cs.getD i (padGenAt C c₀)).word.tail.length + 1 := by
        conv_lhs => rw [hbw' i]
        rfl
      rw [hgi_lt i hi] at hl ht
      have ht' : t < ((cs.map ColouredGen.word)[i]'hi').length := by
        rw [List.getElem_map]
        omega
      rw [hlvl_i i hi.le, hWflat, CombExt.getD_flatten_offset _ _ i hi' t ht', hgi_lt i hi,
        List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_map]
    · have hpad := hgi_ge i (by omega)
      have ht0 : t = 0 := by
        rw [hpad] at ht
        simpa [padGenAt] using ht
      subst ht0
      have hge : (expWord gens (List.ofFn n)).length ≤
          CChain.lvl (fun i => (cs.getD i (padGenAt C c₀)).word.tail.length + 1) 0 i + 0 := by
        rw [← hlvl, Nat.add_zero]
        exact CChain.lvl_mono _ 0 (by omega)
      rw [List.getD_eq_default _ _ hge, hpad]
      rfl
  have hpad0 : ∀ (g : C.ColouredGen Cl letterOf) (_hg : g = padGenAt C c₀) {X : Fin V.pieces}
      {Y : List (Fin V.pieces)} (h : g.word = X :: Y), (castN C h g.state).1 = 0 := by
    intro g hg X Y h
    subst hg
    rw [castN_val]
    exact map_zero (A.castW h)
  have hrep0 : ∀ k, (List.replicate d (0 : L.K)).getD k 0 = 0 := fun k => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  have hexp' : ∀ i, (castN C (hbw' i) (cs.getD i (padGenAt C c₀)).state).1 =
      ((CChain.idxs d ((cs.getD i (padGenAt C c₀)).word.tail.length + 1)).map fun h =>
        (if i < cs.length then β (cs.getD i (padGenAt C c₀)) else List.replicate d 0).getD (CChain.codeOf d h) 0 •
          A.rten1 xs ((cs.getD i (padGenAt C c₀)).word.headD (letterOf c₀)) (cs.getD i (padGenAt C c₀)).word.tail
            h).sum := by
    intro i
    by_cases hi : i < cs.length
    · simp only [hi, ↓reduceIte]
      exact hexp _ (by rw [hgi_lt i hi]; exact hmem _ (List.getElem_mem hi))
    · simp only [hi, ↓reduceIte, hrep0, zero_smul, List.map_const', List.sum_replicate, smul_zero]
      exact hpad0 _ (hgi_ge i (by omega)) (hbw' i)
  have hβ' : ∀ i, (if i < cs.length then β (cs.getD i (padGenAt C c₀)) else List.replicate d 0).length =
      d ^ ((cs.getD i (padGenAt C c₀)).word.tail.length + 1) := by
    intro i
    by_cases hi : i < cs.length
    · simp only [hi, ↓reduceIte]
      exact hβ _ (by rw [hgi_lt i hi]; exact hmem _ (List.getElem_mem hi))
    · simp only [hi, ↓reduceIte, List.length_replicate]
      rw [hgi_ge i (by omega)]
      show d = d ^ (0 + 1)
      rw [Nat.zero_add, pow_one]
  have hbw : ∀ i (hi : i < cs.length), (cs[i]'hi).word = (cs.getD i (padGenAt C c₀)).word.headD (letterOf c₀) ::
      (cs.getD i (padGenAt C c₀)).word.tail := fun i hi => by
    rw [← hgi_lt i hi]
    exact hbw' i
  have hG : ∀ i (hi : i < cs.length), HEq (castN C (hbw' i) (cs.getD i (padGenAt C c₀)).state).1
      (cs[i]'hi).state.1 := fun i hi => by
    rw [castN_val]
    refine (A.castW_heq _ _).trans ?_
    rw [hgi_lt i hi]
  have key : ∀ M (_hM : CChain.lvl (fun i => (cs.getD i (padGenAt C c₀)).word.tail.length + 1) 0 cs.length = M)
      (hWM : expWord gens (List.ofFn n) = pfx (memberAAt gens cls (n, b) c₀ 0) M),
      (CChain.copiesCoords d (hist 0) (fun i => (cs.getD i (padGenAt C c₀)).word.tail.length + 1)
          (fun i => if i < cs.length then β (cs.getD i (padGenAt C c₀)) else List.replicate d 0) 0 [1]
            cs.length).length = CChain.nAt (hist 0) M ∧
      C.cornerL (truncC (expWord gens (List.ofFn n)).length (Dn 0) M)
          (A.castW hWM (C.expState gens (List.ofFn n)).1) =
        ∑ c ∈ Finset.range (CChain.nAt (hist 0) M),
          (CChain.copiesCoords d (hist 0) (fun i => (cs.getD i (padGenAt C c₀)).word.tail.length + 1)
            (fun i => if i < cs.length then β (cs.getD i (padGenAt C c₀)) else List.replicate d 0) 0 [1]
              cs.length).getD c 0 •
            CChain.zN d (C.elemT (memberAAt gens cls (n, b) c₀ 0) (truncC (expWord gens (List.ofFn n)).length (Dn 0))
              xs) (elemOne (memberAAt gens cls (n, b) c₀ 0) (truncC (expWord gens (List.ofFn n)).length (Dn 0)))
              (hist 0) M c := by
    intro M hM hWM
    subst hM
    exact expState_coords hA (memberAAt gens cls (n, b) c₀ 0) (truncC (expWord gens (List.ofFn n)).length (Dn 0)) xs
      (Λ 0) d hd (hist 0) gens (List.ofFn n) (fun i => (cs.getD i (padGenAt C c₀)).word.headD (letterOf c₀))
      (fun i => (cs.getD i (padGenAt C c₀)).word.tail) (fun i => castN C (hbw' i) (cs.getD i (padGenAt C c₀)).state)
      (fun i => if i < cs.length then β (cs.getD i (padGenAt C c₀)) else List.replicate d 0)
      hbw hG hexp' hβ' hab hWM (hD₀ 0) (fun k hk => hlevT 0 (Nat.zero_le _) k (lt_of_lt_of_eq hk hlvl)) hcs0
  obtain ⟨hlen0, hy0⟩ := key (expWord gens (List.ofFn n)).length hlvl h0.symm
  have hmc : ∀ i (hi : i < cs.length), (memberCopiesAt gens β (List.ofFn n)).getD i ([], []) =
      ((cs[i]'hi).word.map Fin.val, β (cs[i]'hi)) := fun i hi => by
    rw [memberCopiesAt, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  have hz₀ : memberZ₀At d (hist 0) gens β (List.ofFn n) =
      CChain.copiesCoords d (hist 0) (fun i => (cs.getD i (padGenAt C c₀)).word.tail.length + 1)
        (fun i => if i < cs.length then β (cs.getD i (padGenAt C c₀)) else List.replicate d 0) 0 [1] cs.length := by
    unfold memberZ₀At
    have hlenM : (memberCopiesAt gens β (List.ofFn n)).length = cs.length := by
      rw [memberCopiesAt, List.length_map]
    rw [hlenM]
    refine CChain.copiesCoords_congr d (hist 0) 0 [1] cs.length (fun i hi => ?_) (fun i hi => ?_)
    · have hl := congrArg List.length (hbw' i)
      rw [hgi_lt i hi, List.length_cons] at hl
      rw [hmc i hi, List.length_map, hgi_lt i hi]
      exact hl
    · rw [hmc i hi]
      simp only [hi, ↓reduceIte]
      rw [hgi_lt i hi]
  have hζ₀ : (memberZ₀At d (hist 0) gens β (List.ofFn n)).length =
      CChain.nAt (hist 0) (expWord gens (List.ofFn n)).length := by
    rw [hz₀]
    exact hlen0
  have hy₀ : C.cornerL (truncC (expWord gens (List.ofFn n)).length (Dn 0) (expWord gens (List.ofFn n)).length)
      (A.castW h0.symm (C.expState gens (List.ofFn n)).1) =
      ∑ c ∈ Finset.range (CChain.nAt (hist 0) (expWord gens (List.ofFn n)).length),
        (memberZ₀At d (hist 0) gens β (List.ofFn n)).getD c 0 •
          CChain.zN d (C.elemT (memberAAt gens cls (n, b) c₀ 0) (truncC (expWord gens (List.ofFn n)).length (Dn 0))
            xs) (elemOne (memberAAt gens cls (n, b) c₀ 0) (truncC (expWord gens (List.ofFn n)).length (Dn 0)))
            (hist 0) (expWord gens (List.ofFn n)).length c := by
    rw [hz₀]
    exact hy0
  obtain ⟨hlen, hel⟩ := routeMor_coords hA hpass (unitCross hA hpass) hφ hW₀ hjs
    (fun t k => truncC (expWord gens (List.ofFn n)).length (Dn t) k) (fun t _ => Λ t) (fun t _ => hD₀ t) hT
    (fun t _ => by rw [truncC_of_le _ _ le_rfl]; exact isOE_nmor hA _) hDsw hU Etab hE hist hu hf hlevT hue hd
    (memberZ₀At d (hist 0) gens β (List.ofFn n)) hζ₀ h0 hn (C.expState gens (List.ofFn n)) hy₀
  have hz : ∀ c, CChain.zN d (C.elemT (memberAAt gens cls (n, b) c₀ (memberJsAt gens cls (n, b)).length)
        (truncC (expWord gens (List.ofFn n)).length (Dn (memberJsAt gens cls (n, b)).length)) xs)
      (elemOne (memberAAt gens cls (n, b) c₀ (memberJsAt gens cls (n, b)).length)
        (truncC (expWord gens (List.ofFn n)).length (Dn (memberJsAt gens cls (n, b)).length)))
      (hist (memberJsAt gens cls (n, b)).length) (expWord gens (List.ofFn n)).length c =
      CChain.zN d (C.elemT (memberAAt gens cls (n, b) c₀ (memberJsAt gens cls (n, b)).length)
        (fun k => (Dn (memberJsAt gens cls (n, b)).length k).1) xs)
      (elemOne (memberAAt gens cls (n, b) c₀ (memberJsAt gens cls (n, b)).length)
        (fun k => (Dn (memberJsAt gens cls (n, b)).length k).1))
      (hist (memberJsAt gens cls (n, b)).length) (expWord gens (List.ofFn n)).length c :=
    CChain.zN_congr d _ _ (fun j hj => elemT_truncC (expWord gens (List.ofFn n)).length
      (Dn (memberJsAt gens cls (n, b)).length) xs hj)
      (fun j hj => truncC_of_le (expWord gens (List.ofFn n)).length (Dn (memberJsAt gens cls (n, b)).length) hj)
  simp only [hz, truncC_of_le _ _ le_rfl] at hel
  exact ⟨hlen, hel⟩

/-- **The coordinates of a cut member over a record of its word** (Section 15): the corner projection
of a member `m` of the canonical family on a word `U` of read pieces has, over the flagged members of a record `histP`
of `U` whose levels hold, the coordinates obtained from the coordinates `memberCoordsAt` at the end of the routing over
the records `histN` of the routed words by the change of coordinates `CChain.convertCoords`. -/
theorem memberRouteAt {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (d : ℕ) (ue : Fin V.pieces → List L.K)
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K) (gens : List (C.ColouredGen Cl letterOf)) (c₀ : Cl)
    (β : C.ColouredGen Cl letterOf → List L.K) (U : List (Fin V.pieces)) (cls : Fin U.length → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (m : C.NMor [] U) (N : ℕ)
    (Dn : ∀ t k, C.NMor [] (pfx (memberAAt gens cls nb c₀ t) k))
    (histN : ℕ → List (CChain.Entry L.K)) (histP : List (CChain.Entry L.K))
    (hfin : U = pfx (memberAAt gens cls nb c₀ (memberJsAt gens cls nb).length) N)
    (hA : A.Laws) (hpass : C.CompPasses) (hUlive : C.LiveWord U) (hxs : ∀ b g, A.IsOE [b] (xs b g)) (hd : 0 < d)
    (hue : ∀ b, (ue b).length = d)
    (hunit : ∀ b, ∑ g ∈ Finset.range d, (ue b).getD g 0 • xs b g = (NMor.unitWord C [b]).1)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    (hgens : ∀ g ∈ gens, g.word ≠ []) (hβ : ∀ g ∈ gens, (β g).length = d ^ g.word.length)
    (hexp : ∀ g ∈ gens, ∀ (b : Fin V.pieces) (w : List (Fin V.pieces)) (hw : g.word = b :: w),
      A.castW hw g.state.1 = ((CChain.idxs d (w.length + 1)).map fun h =>
        (β g).getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum)
    (hcls : ∀ i, letterOf (cls i) = U.get i) (hm : canonicalPlacement C U cls gens nb = some m)
    (hN : (expWord gens (List.ofFn nb.1)).length = N) (hN0 : 0 < N)
    (hD : ∀ t k, (Dn t k).ω = opCoords (pfx (memberAAt gens cls nb c₀ t) k)
      (V.classAverageOp (pfx (memberAAt gens cls nb c₀ t) k)
        (clsPfx (memberClAt gens cls nb c₀ t) (memberAAt gens cls nb c₀ t) k)))
    (hlevN : ∀ t ≤ (memberJsAt gens cls nb).length, ∀ k < N,
      CChain.LevelOK d (C.elemT (memberAAt gens cls nb c₀ t) (fun k => (Dn t k).1) xs)
        (elemOne (memberAAt gens cls nb c₀ t) (fun k => (Dn t k).1)) (histN t) k)
    (hfN : ∀ t < (memberJsAt gens cls nb).length, ∀ k < N, CChain.FlagsOK d (histN t) k)
    (hlevP : ∀ k < N, CChain.LevelOK d
      (C.elemT (memberAAt gens cls nb c₀ (memberJsAt gens cls nb).length)
        (fun k => (Dn (memberJsAt gens cls nb).length k).1) xs)
      (elemOne (memberAAt gens cls nb c₀ (memberJsAt gens cls nb).length)
        (fun k => (Dn (memberJsAt gens cls nb).length k).1)) histP k) :
    C.cornerL (Dn (memberJsAt gens cls nb).length N).1 (A.castW hfin m.1) =
      ∑ c ∈ Finset.range (CChain.nAt histP N),
        (CChain.convertCoords d (histN (memberJsAt gens cls nb).length) histP N
          (memberCoordsAt d ue Etab gens cls nb c₀ β histN N)).getD c 0 •
          CChain.zN d (C.elemT (memberAAt gens cls nb c₀ (memberJsAt gens cls nb).length)
              (fun k => (Dn (memberJsAt gens cls nb).length k).1) xs)
            (elemOne (memberAAt gens cls nb c₀ (memberJsAt gens cls nb).length)
              (fun k => (Dn (memberJsAt gens cls nb).length k).1)) histP N c := by
  have hU : ∀ b, A.mLetter xs ue b none = (NMor.unitWord C [b]).1 := fun b => by
    show ∑ g ∈ Finset.range (ue b).length, (ue b).getD g 0 • xs b g = _
    rw [hue b]
    exact hunit b
  have hβ' : ∀ g ∈ gens, (β g).length = d ^ (g.word.tail.length + 1) := fun g hg => by
    rw [hβ g hg]
    conv_lhs => rw [CombExt.cons_headD_tail (letterOf c₀) (hgens g hg)]
    rfl
  have hexp' : ∀ g (hg : g ∈ gens), (castN C (CombExt.cons_headD_tail (letterOf c₀) (hgens g hg)) g.state).1 =
      ((CChain.idxs d (g.word.tail.length + 1)).map fun h =>
        (β g).getD (CChain.codeOf d h) 0 • A.rten1 xs (g.word.headD (letterOf c₀)) g.word.tail h).sum :=
    fun g hg => by
      rw [castN_val]
      exact hexp g hg _ _ _
  obtain ⟨hlen, hel⟩ := member_route_coordsAt hA hpass hxs hd hue hU Etab hE gens c₀ hgens β hβ' hexp' U hUlive cls
    hcls nb m hm hN hN0 Dn hD histN hlevN hfN hfin
  refine CChain.convertSpec d _ _ _ _ N hd hlevP _ _ ?_
  rw [hel, hlen]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
