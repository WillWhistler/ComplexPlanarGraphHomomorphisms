module

public import SymPlGH.Even.Direct.DrawingNumbers
public import SymPlGH.Even.Direct.Tag1MoveGrowth
public import SymPlGH.Even.Direct.Bigon.BigonOldNodes
public import SymPlGH.Even.Direct.Core.CoreSweepCap

/-!
# The numbers after the black bigon move

Lemma 14.23 (the count) and Lemma 14.34. The steps of the writer of tag 1 keep the
numbers of a state below a bound `B` (`MacroState.NumbersBelow`) when `B` is above the labels of the table, the names
the steps write and the length of the word program after the move: a two-leg COPY node before a corner
(`…insertHostCopy`), a permuted COPY node (`…permCopy`), a strip on the empty word (`…insertStrip`), the bundling of a
chain and its clearing through a COPY node (`…bundleChainStep`, `…clearStep`, `…clearOpt`), the preparation of the two
endpoints (`…sideA`, `…sideBX`, `…sideBY`), the deletion of the face (`…deleteFace`, `…closeFace`) and the merges of two
COPY nodes (`…mergeRegion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The names of the links of a chain below `B`. -/
def LinksBelow (B : ℕ) (links : List StripLink) : Prop := ∀ l ∈ links, l.1 ≤ B ∧ l.2.1 ≤ B ∧ l.2.2.1 ≤ B

/-- The names of a chain of moved strips below `B`. -/
def TriplesBelow (B : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Prop := ∀ t ∈ ts, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2 ≤ B

section Chains

variable {B : ℕ}

/-- The strip chain of bounded triples has numbers below `B`. -/
theorem stripChain_numbersBelow {label : ℕ} (hl : label ≤ B) :
    ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)), yIn ≤ B → TriplesBelow B ts →
      ∀ v ∈ stripChain label yIn ts, v.NumbersBelow B
  | _, [], _, _, v, hv => absurd hv List.not_mem_nil
  | yIn, (o, f, w) :: rest, hy, hts, v, hv => by
      have h₀ := hts _ List.mem_cons_self
      simp only [stripChain, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact stripNode_numbersBelow hl h₀.1 hy h₀.2.2 h₀.2.1
      · exact stripChain_numbersBelow hl w rest h₀.2.2 (fun t ht => hts t (List.mem_cons_of_mem _ ht)) v hv

/-- The clearing chain of bounded names is bounded. -/
theorem clearChain_triplesBelow {base K J : ℕ} {os : List ℕ} {i : ℕ}
    (ho : ∀ o ∈ os, o ≤ B) (hs : ∀ j ≤ J, sweepName base K j ≤ B) (hJ : i + 2 * os.length ≤ J) :
    TriplesBelow B (clearChain base K os i) := by
  intro t ht
  obtain ⟨h₁, ⟨j, hj, e⟩, ⟨j', hj', e'⟩⟩ := clearChain_mem_names base K os i t ht
  rw [e, e']
  exact ⟨ho _ h₁, hs j (by omega), hs j' (by omega)⟩

/-- The reversed clearing chain of bounded names is bounded. -/
theorem clearChainRev_triplesBelow {base K J : ℕ} {os : List ℕ}
    (ho : ∀ o ∈ os, o ≤ B) (hs : ∀ j ≤ J, sweepName base K j ≤ B) (hJ : 2 * os.length ≤ J) :
    TriplesBelow B (clearChainRev base K os) := by
  intro t ht
  have hts := clearChain_triplesBelow (os := os.reverse) (i := 0) (fun o h => ho o (List.mem_reverse.mp h)) hs
    (by rw [List.length_reverse]; omega)
  obtain ⟨a, b, c⟩ := revChain_names ht
  obtain ⟨x, hx, ex⟩ := List.mem_map.mp a
  obtain ⟨y, hy, ey⟩ := List.mem_map.mp b
  obtain ⟨z, hz, ez⟩ := List.mem_map.mp c
  exact ⟨ex ▸ (hts x hx).1, ey ▸ (hts y hy).2.1, ez ▸ (hts z hz).2.2⟩

/-- The output of a bounded chain is bounded. -/
theorem chainOut_le_of {yIn : ℕ} {ts : List (ℕ × ℕ × ℕ)} (hy : yIn ≤ B)
    (hts : TriplesBelow B ts) : chainOut yIn ts ≤ B := by
  rcases chainOut_eq_or_mem yIn ts with e | e
  · rw [e]; exact hy
  · obtain ⟨t, ht, e'⟩ := List.mem_map.mp e
    rw [← e']; exact (hts t ht).2.2

/-- The endpoints at the end of a sweep keep their numbers below `B` when the slots of the sweep are below `B`. -/
theorem sweepEnd_numbersBelow (sh : Bool) (base K J : ℕ) (hs : ∀ k' ≤ K, ∀ j ≤ J, sweepName base k' j ≤ B) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (U V : SlideSide) (uOut vIn : ℕ), k + 2 * fs.length ≤ K →
      U.NumbersBelow B → V.NumbersBelow B →
      (sweepEnd sh base n k fs U V uOut vIn).1.NumbersBelow B ∧
        (sweepEnd sh base n k fs U V uOut vIn).2.1.NumbersBelow B
  | 0, _, _, _, _, _, _, _, hU, hV => ⟨hU, hV⟩
  | _ + 1, _, [], _, _, _, _, _, hU, hV => ⟨hU, hV⟩
  | n + 1, k, f :: rest, U, V, uOut, vIn, hK, hU, hV => by
      simp only [List.length_cons] at hK
      simp only [sweepEnd]
      split_ifs
      · exact sweepEnd_numbersBelow sh base K J hs n (k+1) rest _ V _ vIn (by omega)
          (hU.with_y₁ (hs k (by omega) 0 (Nat.zero_le _))) hV
      · refine sweepEnd_numbersBelow sh base K J hs n (k+2) _ U _ uOut _ ?_ hU
          (hV.with_y₂ (hs (k+1) (by omega) 0 (Nat.zero_le _)))
        rw [shiftPath_length, List.length_map]
        omega

end Chains

namespace MacroState.NumbersBelow

variable {B : ℕ} {s : MacroState}

/-- **A merge of ribbons keeps the numbers below `B`** when the ribbons it merges into are below `B`. -/
theorem mergeRegion (h : s.NumbersBelow B) {R : List MacroVertex} {I : List ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ p ∈ pairs, p.1 ≤ B) : MacroState.NumbersBelow B (s.1.mergeRegion R I pairs, s.2) := by
  obtain ⟨hw, hr, hv, he, hs, hpr, hn⟩ := h
  refine ⟨hw, fun r hr' => hr r (List.mem_filter.mp hr').1, fun v hv' => ?_, he, hs, hpr, hn⟩
  obtain ⟨v', hv'', rfl⟩ := List.mem_map.mp hv'
  obtain ⟨h₁, h₂, h₃⟩ := hv v' ((eraseAll_sublist' _ _).subset hv'')
  refine ⟨fun l hl => h₁ l hl, fun e he' => h₂ e he', fun p hp' => ?_⟩
  simp only [renameNode, List.mem_map] at hp'
  obtain ⟨q, hq, rfl⟩ := hp'
  rcases mergeRename_mem pairs q.1 with e | ⟨p, hp'', -, e⟩
  · rw [e]
    exact h₃ q hq
  · rw [e]
    exact hp p hp''

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A permuted COPY node keeps the numbers below `B`** when its new legs are below `B`. -/
theorem permCopy (h : s.NumbersBelow B) (hc : T.L.copy ≤ B) {l l' : List ℕ} (hl : ∀ x ∈ l', x ≤ B) :
    MacroState.NumbersBelow B (T.permCopy s.1 l l', s.2) := by
  unfold ReplayTable.permCopy
  refine h.replaceRegion (fun v hv => ?_) (fun p hp => absurd hp List.not_mem_nil)
  rw [List.mem_singleton] at hv
  subst hv
  exact copyNode_numbersBelow hc hl

/-- **A two-leg COPY node before a corner keeps the numbers below `B`.** -/
theorem insertHostCopy (h : s.NumbersBelow B) (hc : T.L.copy ≤ B) {label r bin bout u : ℕ} (hl : label ≤ B)
    (hn : ∀ x ∈ [r, bin, bout, u], x ≤ B) :
    MacroState.NumbersBelow B (T.insertHostCopy s.1 label r bin bout u, s.2) := by
  have hr := hn r (by simp)
  have hbin := hn bin (by simp)
  have hbout := hn bout (by simp)
  have hu := hn u (by simp)
  unfold ReplayTable.insertHostCopy
  refine h.replaceRegion (fun v hv => ?_) (fun p hp => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact cornerNode_numbersBelow hl hr hu hbout
    · exact copyNode_numbersBelow hc fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption
  · rw [List.mem_singleton] at hp
    subst hp
    exact ⟨hu, h.address_le bin⟩

/-- **A strip on the empty word keeps the numbers below `B`.** -/
theorem insertStrip (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hc : T.L.copy ≤ B) {t : Bool} (hst : T.strip t ≤ B)
    {ra ra' y y' e₀ : ℕ} {others : List ℕ} (hn : ∀ x ∈ [ra, ra', y, y', e₀], x ≤ B) (ho : ∀ o ∈ others, o ≤ B) :
    MacroState.NumbersBelow B (T.insertStrip s.1 t ra ra' y y' e₀ others, s.2) := by
  have hra := hn ra (by simp)
  have hra' := hn ra' (by simp)
  have hy := hn y (by simp)
  have hy' := hn y' (by simp)
  have he₀ := hn e₀ (by simp)
  unfold ReplayTable.insertStrip
  refine h.replaceRegion (fun v hv => ?_) (fun p hp => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact copyNode_numbersBelow hc fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hra'
        · exact ho x hx
    · exact bundleNode_numbersBelow h5 he₀ he₀ hy' fun p hp => absurd hp List.not_mem_nil
    · exact stripNode_numbersBelow hst hra hy hy' hra'
    · exact unbundleNode_numbersBelow h5 he₀ he₀ hy fun p hp => absurd hp List.not_mem_nil
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨hra', h.address_le ra⟩
    · exact ⟨hy, he₀⟩
    · exact ⟨hy', he₀⟩

/-- **The bundling of a chain keeps the numbers below `B`** when the program after its concatenated word is below
`B`. -/
theorem bundleChainStep (h : s.NumbersBelow B) (h5 : 5 ≤ B) {t : Bool} (hst : T.strip t ≤ B)
    {root : ℕ} {links : List StripLink} {B₁ B₂ e₀ : ℕ} (hn : ∀ x ∈ [root, B₁, B₂, e₀], x ≤ B)
    (hl : LinksBelow B links) (hW : (s.1.withCross (chainCross links)).1.length ≤ B) :
    MacroState.NumbersBelow B (T.bundleChainStep s.1 t root links B₁ B₂ e₀, s.2) := by
  have hroot := hn root (by simp)
  have hB₁ := hn B₁ (by simp)
  have hB₂ := hn B₂ (by simp)
  have he₀ := hn e₀ (by simp)
  have hw : s.1.crossAt (chainCross links) ≤ B := (Macro.crossAt_lt _ _).le.trans hW
  have hξ : ∀ p ∈ chainCross links, p.1 ≤ B := fun p hp => by
    obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hp
    unfold linkOuter
    split_ifs
    · exact (hl l hl').2.1
    · exact (hl l hl').1
  have hc := h.withCross (by omega) hW
  unfold ReplayTable.bundleChainStep
  refine hc.replaceRegion (fun v hv => ?_) (fun p hp => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact bundleNode_numbersBelow h5 he₀ hw hB₂ hξ
    · exact stripNode_numbersBelow hst hroot hB₁ hB₂ (linkEnd_le _ _ hroot fun l h => (hl l h).2.2)
    · refine unbundleNode_numbersBelow h5 he₀ hw hB₁ fun p hp => ?_
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hp
      obtain ⟨l, hl', e⟩ := chainPartner_mem links hl₀
      rw [e]
      unfold linkInner
      split_ifs
      · exact (hl l hl').1
      · exact (hl l hl').2.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨hB₁, hw⟩
    · exact ⟨hB₂, hw⟩

/-- **The clearing of a chain through a COPY node keeps the numbers below `B`.** -/
theorem clearStep (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hc : T.L.copy ≤ B) {t : Bool} (hst : T.strip t ≤ B)
    {root : ℕ} {links : List StripLink} {ts : List (ℕ × ℕ × ℕ)} {B₁ B₂ e₀ : ℕ}
    (hn : ∀ x ∈ [root, B₁, B₂, e₀], x ≤ B) (hl : LinksBelow B links) (hts : TriplesBelow B ts)
    (hW : (s.1.withCross (chainCross links)).1.length ≤ B) :
    MacroState.NumbersBelow B (T.clearStep s.1 t root links ts B₁ B₂ e₀, s.2) := by
  have hb := h.bundleChainStep T h5 hst hn hl hW
  have hroot := hn root (by simp)
  have hB₁ := hn B₁ (by simp)
  have hend : linkEnd root links ≤ B := linkEnd_le _ _ hroot fun l h => (hl l h).2.2
  unfold ReplayTable.clearStep
  refine hb.replaceRegion (fun v hv => ?_) (fun p hp => ?_)
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact copyNode_numbersBelow hc fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hend
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hx
          exact (hts t' ht').2.1
    · exact stripChain_numbersBelow hst B₁ ts hB₁ hts v hv
  · simp only [moveStripFresh, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨t', ht', rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨(hts t' ht').2.1, hb.address_le root⟩
    · obtain ⟨t', ht', e⟩ := List.mem_map.mp (chainMiddles_mem ts w hw)
      exact ⟨e ▸ (hts t' ht').2.2, hb.address_le B₁⟩

/-- **The optional clearing of a chain keeps the numbers below `B`** when the program after it is below `B`. -/
theorem clearOpt (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hc : T.L.copy ≤ B) {t : Bool} (hst : T.strip t ≤ B)
    {root : ℕ} {links : List StripLink} {ts : List (ℕ × ℕ × ℕ)} {B₁ B₂ e₀ : ℕ}
    (hn : ∀ x ∈ [root, B₁, B₂, e₀], x ≤ B) (hl : LinksBelow B links) (hts : TriplesBelow B ts)
    (hW : (T.clearOpt s.1 t root links ts B₁ B₂ e₀).1.length ≤ B) :
    MacroState.NumbersBelow B (T.clearOpt s.1 t root links ts B₁ B₂ e₀, s.2) := by
  have hroot := hn root (by simp)
  have hend : linkEnd root links ≤ B := linkEnd_le _ _ hroot fun l h => (hl l h).2.2
  unfold ReplayTable.clearOpt at hW ⊢
  split_ifs with hnil
  · exact h
  · simp only [hnil, ↓reduceIte] at hW
    have h₁ := h.permCopy T hc (l := root :: ts.map (·.1)) (l' := root :: (ts.map (·.1)).reverse) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hroot
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact (hts t' ht').1
    have hrev : TriplesBelow B (revChain ts) := fun t' ht' => by
      obtain ⟨a, b, c⟩ := revChain_names ht'
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp a
      obtain ⟨y, hy, ey⟩ := List.mem_map.mp b
      obtain ⟨z, hz, ez⟩ := List.mem_map.mp c
      exact ⟨ex ▸ (hts x hx).1, ey ▸ (hts y hy).2.1, ez ▸ (hts z hz).2.2⟩
    refine (h₁.clearStep T h5 hc hst hn hl hrev hW).permCopy T hc fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hend
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hx
      exact (hts t' ht').2.1

/-- **The first half of the preparation of an endpoint keeps the numbers below `B`.** -/
theorem sideA (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hc : T.L.copy ≤ B) {t : Bool} (hst : T.strip t ≤ B)
    {ra : ℕ} {others : List ℕ} {La : List StripLink} {base K e₀ : ℕ} (hra : ra ≤ B) (he₀ : e₀ ≤ B)
    (ho : ∀ o ∈ others, o ≤ B) (hLa : LinksBelow B La)
    (hs : ∀ j ≤ 2 * others.length + 2, sweepName base K j ≤ B ∧ sweepName base (K+1) j ≤ B)
    (hW : (T.sideA s.1 t ra others La base K e₀).1.length ≤ B) :
    MacroState.NumbersBelow B (T.sideA s.1 t ra others La base K e₀, s.2) := by
  have s₀ := (hs 0 (by omega)).1
  have s₁ := (hs 1 (by omega)).1
  have s₂ := (hs 2 (by omega)).1
  have t₀ := (hs 0 (by omega)).2
  have hts := clearChainRev_triplesBelow (base := base) (K := K+1) ho (fun j hj => (hs j hj).2) (by omega)
  have hi := h.insertStrip T h5 hc hst (ra := ra) (ra' := sweepName base K 0) (y := sweepName base K 1)
    (y' := sweepName base K 2) (e₀ := e₀) (others := others) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) ho
  unfold ReplayTable.sideA at hW ⊢
  refine hi.clearOpt T h5 hc hst (fun x hx => ?_) (fun l hl => ?_) hts hW
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact s₀
    · exact t₀
    · exact chainOut_le_of t₀ hts
    · exact he₀
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨s₁, s₂, hra⟩
    · exact hLa l hl

/-- **The second half of the preparation of the endpoint `x` keeps the numbers below `B`.** -/
theorem sideBX (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hc : T.L.copy ≤ B) {t : Bool} (hst : T.strip t ≤ B)
    {ℓ f : ℕ} {rest : List ℕ} {L : List StripLink} {base K e₀ : ℕ} (hℓ : ℓ ≤ B) (hf : f ≤ B) (he₀ : e₀ ≤ B)
    (hr : ∀ o ∈ rest, o ≤ B) (hL : LinksBelow B L) (hs : ∀ j ≤ 2 * rest.length + 2, sweepName base K j ≤ B)
    (hW : (T.sideBX s.1 t ℓ f rest L base K e₀).1.length ≤ B) :
    MacroState.NumbersBelow B (T.sideBX s.1 t ℓ f rest L base K e₀, s.2) := by
  have hts := clearChainRev_triplesBelow (base := base) (K := K) (os := ℓ :: rest)
    (fun o ho => by rcases List.mem_cons.mp ho with rfl | ho; exacts [hℓ, hr o ho]) hs
    (by simp only [List.length_cons]; omega)
  have hend : linkEnd f L ≤ B := linkEnd_le _ _ hf fun l h => (hL l h).2.2
  have h₁ := h.permCopy T hc (l := ℓ :: (rest ++ [f])) (l' := f :: ℓ :: rest) fun x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hf
    · exact hℓ
    · exact hr x hx
  unfold ReplayTable.sideBX at hW ⊢
  refine (h₁.clearOpt T h5 hc hst (fun x hx => ?_) hL hts hW).permCopy T hc fun x hx => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hf
    · exact hs 0 (by omega)
    · exact chainOut_le_of (hs 0 (by omega)) hts
    · exact he₀
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hs _ (by omega)
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
        exact (clearChain_triplesBelow (os := rest.reverse) (i := 0) (fun o h => hr o (List.mem_reverse.mp h))
          hs (by rw [List.length_reverse]; omega) t' ht').2.1
      · rw [List.mem_singleton] at hx
        rw [hx]
        exact hend

/-- **The second half of the preparation of the endpoint `y` keeps the numbers below `B`.** -/
theorem sideBY (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hc : T.L.copy ≤ B) {t : Bool} (hst : T.strip t ≤ B)
    {ℓ f : ℕ} {rest : List ℕ} {L : List StripLink} {base K e₀ : ℕ} (hℓ : ℓ ≤ B) (hf : f ≤ B) (he₀ : e₀ ≤ B)
    (hr : ∀ o ∈ rest, o ≤ B) (hL : LinksBelow B L) (hs : ∀ j ≤ 2 * rest.length + 2, sweepName base K j ≤ B)
    (hW : (T.sideBY s.1 t ℓ f rest L base K e₀).1.length ≤ B) :
    MacroState.NumbersBelow B (T.sideBY s.1 t ℓ f rest L base K e₀, s.2) := by
  have hts := clearChainRev_triplesBelow (base := base) (K := K) (os := rest ++ [ℓ])
    (fun o ho => by
      rcases List.mem_append.mp ho with ho | ho
      · exact hr o ho
      · rw [List.mem_singleton] at ho; rw [ho]; exact hℓ) hs
    (by simp only [List.length_append, List.length_singleton]; omega)
  have hend : linkEnd f L ≤ B := linkEnd_le _ _ hf fun l h => (hL l h).2.2
  have h₁ := h.permCopy T hc (l := ℓ :: f :: rest) (l' := f :: (rest ++ [ℓ])) fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf
    · rcases List.mem_append.mp hx with hx | hx
      · exact hr x hx
      · rw [List.mem_singleton] at hx; rw [hx]; exact hℓ
  unfold ReplayTable.sideBY at hW ⊢
  refine (h₁.clearOpt T h5 hc hst (fun x hx => ?_) hL hts hW).permCopy T hc fun x hx => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hf
    · exact hs 0 (by omega)
    · exact chainOut_le_of (hs 0 (by omega)) hts
    · exact he₀
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hs 1 (by omega)
    · exact hend
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact (clearChain_triplesBelow (os := rest.reverse) (i := 2) (fun o h => hr o (List.mem_reverse.mp h))
        hs (by rw [List.length_reverse]; omega) t' ht').2.1

/-- **The deletion of the face keeps the numbers below `B`.** -/
theorem deleteFace (h : s.NumbersBelow B) (hc : T.L.copy ≤ B) {t : Bool} {ℓA ℓQ h₁ h₂ : ℕ} {ox oy : List ℕ}
    (hox : ∀ o ∈ ox, o ≤ B) (hoy : ∀ o ∈ oy, o ≤ B) :
    MacroState.NumbersBelow B (T.deleteFace s.1 t ℓA ℓQ h₁ h₂ ox oy, s.2) := by
  unfold ReplayTable.deleteFace
  refine h.replaceRegion (fun v hv => ?_) (fun p hp => absurd hp List.not_mem_nil)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact copyNode_numbersBelow hc hox
  · exact copyNode_numbersBelow hc hoy

/-- **The closing of the face keeps the numbers below `B`.** -/
theorem closeFace (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hc : T.L.copy ≤ B)
    (hst : ∀ t, T.strip t ≤ B) {t : Bool} {U V : SlideSide} {uIn w base k e₀ : ℕ} (he₀ : e₀ ≤ B)
    (hU : SlideSide.NumbersBelow B U) (hV : SlideSide.NumbersBelow B V)
    (hs : ∀ j ≤ 2 * (U.others.length + V.others.length) + 4, sweepName base k j ≤ B ∧ sweepName base (k+1) j ≤ B)
    (hW : (T.closeFace s.1 t U V uIn w base k e₀).1.length ≤ B) :
    MacroState.NumbersBelow B (T.closeFace s.1 t U V uIn w base k e₀, s.2) := by
  obtain ⟨Un, Ur, Uℓ, Uy₁, Uy₂, -, -, Uo⟩ := hU.fields
  obtain ⟨Vn, Vr, Vℓ, Vy₁, Vy₂, -, -, Vo⟩ := hV.fields
  have tV := clearChain_triplesBelow (base := base) (K := k) (os := V.others ++ [V.r]) (i := 0)
    (fun o ho => by
      rcases List.mem_append.mp ho with ho | ho
      · exact Vo o ho
      · rw [List.mem_singleton] at ho; rw [ho]; exact Vr) (fun j hj => (hs j hj).1)
    (by simp only [List.length_append, List.length_singleton]; omega)
  have tU := clearChain_triplesBelow (base := base) (K := k+1) (os := U.r :: U.others) (i := 0)
    (fun o ho => by rcases List.mem_cons.mp ho with rfl | ho; exacts [Ur, Uo o ho]) (fun j hj => (hs j hj).2)
    (by simp only [List.length_cons]; omega)
  unfold ReplayTable.closeFace at hW ⊢
  have hW₂ := hW
  have hW₁ := (T.progExtends_clearOpt _ _ _ _ _ _ _ _).length_le.trans hW
  have c₁ := h.clearOpt T h5 hc (hst _) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Vn
      · exact (hs 0 (by omega)).1
      · exact chainOut_le_of (hs 0 (by omega)).1 tV
      · exact he₀)
    (fun l hl => by
      rw [List.mem_singleton] at hl
      rw [hl]
      exact ⟨Vy₁, Vy₂, Vℓ⟩) tV hW₁
  have c₂ := c₁.clearOpt T h5 hc (hst _) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Un
      · exact (hs 0 (by omega)).2
      · exact chainOut_le_of (hs 0 (by omega)).2 tU
      · exact he₀)
    (fun l hl => by
      rw [List.mem_singleton] at hl
      rw [hl]
      exact ⟨Uy₁, Uy₂, Uℓ⟩) tU hW₂
  refine c₂.deleteFace T hc (fun o ho => ?_) (fun o ho => ?_)
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ho
    exact (tV t' ht').2.1
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ho
    exact (tU t' ht').2.1

/-- **The sweep keeps the numbers below `B`** when `B` is above the labels, the names of the leaves of the interval and
of the two endpoints, the slots of the sweep, and the program after the sweep. -/
theorem sweep (s : Bool) (base e₀ K J : ℕ) (h5 : 5 ≤ B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    (he₀ : e₀ ≤ B) (hs : ∀ k' ≤ K, ∀ j ≤ J, sweepName base k' j ≤ B) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (st : MacroState) (U V : SlideSide) (uIn vIn : ℕ),
      k + 2 * fs.length ≤ K → 6 + 4 * (fs.map fun f => f.links.length + 2).sum ≤ J → st.NumbersBelow B →
      (∀ f ∈ fs, LeafNamesLe B f ∧ f.decoder ≤ B) → U.NumbersBelow B → V.NumbersBelow B → uIn ≤ B → vIn ≤ B →
      (T.sweep s base e₀ n k fs st.1 U V uIn vIn).1.length ≤ B →
      MacroState.NumbersBelow B (T.sweep s base e₀ n k fs st.1 U V uIn vIn, st.2) := by
  intro n
  induction n with
  | zero => intro k fs st U V uIn vIn _ _ hst _ _ _ _ _ _; exact hst
  | succ n ih =>
      intro k fs st U V uIn vIn hK hJ hst hfs hU hV huIn hvIn hW
      rcases fs with _ | ⟨f, rest⟩
      · exact hst
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hK hJ
      obtain ⟨hf, hd⟩ := hfs f List.mem_cons_self
      have hrest : ∀ g ∈ rest, LeafNamesLe B g ∧ g.decoder ≤ B := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
      obtain ⟨Un, Ur, Uℓ, Uy₁, Uy₂, Ubin, Ubout, Uo⟩ := hU.fields
      obtain ⟨Vn, Vr, Vℓ, Vy₁, Vy₂, Vbin, Vbout, Vo⟩ := hV.fields
      have hleg : linkEnd f.leg f.links ≤ B := linkEnd_le _ _ hf.2.1 fun l h => (hf.2.2.2.2 l h).2.2
      by_cases hsh : f.shore = s
      · simp only [ReplayTable.sweep, hsh, ↓reduceIte] at hW ⊢
        have k₀ := hs k (by omega) 0 (by omega)
        have k₁ := hs k (by omega) 1 (by omega)
        have k₂ := hs k (by omega) 2 (by omega)
        have k₃ := hs k (by omega) 3 (by omega)
        have hp := hst.slideAfterPlane T hlab (t := s) hf hd (ℓA := U.ℓ) (nA := U.n) (rB := U.r) (y₁ := U.y₁)
          (y₂ := U.y₂) (ym := sweepName base k 0) (hin := uIn) (hmid := f.hostIn) (hout := f.hostOut) (bin := U.bin)
          (bout := U.bout) (b₀ := sweepName base k 1) (g := sweepName base k 2) (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | assumption | exact hf.2.2.2.1) Uo
        have hj := hp.junctionAfter h5 (label := T.strip f.shore) (legIn := linkEnd f.leg f.links) (yIn := U.y₁)
          (y := sweepName base k 0) (legOut := sweepName base k 2) (yo := sweepName base k 3) (e₀ := e₀)
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | assumption | exact (hlab.2 _).1)
        exact ih (k+1) rest _ { U with y₁ := sweepName base k 0 } V uIn vIn (by omega) (by omega) hj hrest
          (hU.with_y₁ k₀) hV huIn hvIn hW
      · simp only [ReplayTable.sweep, hsh, ↓reduceIte] at hW ⊢
        have k₀ := hs k (by omega) 0 (by omega)
        have k₃ := hs k (by omega) 3 (by omega)
        have k₄ := hs k (by omega) 4 (by omega)
        have k₅ := hs k (by omega) 5 (by omega)
        have l₀ := hs (k+1) (by omega) 0 (by omega)
        have l₁ := hs (k+1) (by omega) 1 (by omega)
        have l₂ := hs (k+1) (by omega) 2 (by omega)
        have hσ : ∀ e, sweepPassName base k rest e ≤ B := sweepPassName_le hs (by omega) (by omega)
        -- the pass of the corner of the leaf over the rest of the interval
        have hpass : MacroState.NumbersBelow B (T.passOpt st.1 (!s) (sweepPassName base k rest) rest
            (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3) (sweepName base k 4)
            (sweepName base k 5) e₀, st.2) := by
          by_cases hnil : rest = []
          · subst hnil
            simp only [ReplayTable.passOpt, ↓reduceIte]
            exact hst
          · refine hst.passOpt T h5 hlab (fun x hx => ?_) hrest hσ ?_
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | assumption | exact hf.2.2.1 | exact hf.2.2.2.1
            · refine le_trans ?_ hW
              refine (ProgExtends.of_eq (d := st.1.withCross (pathCrossings rest)) ?_).length_le.trans
                ((T.progExtends_slideBeforeJ _ _ _ _ _ _ _ _ _).trans (T.progExtends_sweep _ _ _ _ _ _ _ _ _ _ _)
                  |>.length_le)
              simp only [ReplayTable.passOpt, hnil, ↓reduceIte, ReplayTable.passStep]
              rfl
        have hf' := hf.passedLeaf rest k₃ k₄ k₅ hvIn
        have hlink' : linkEnd f.leg (passLinks rest f.links (sweepName base k 3) (sweepName base k 4)
            (sweepName base k 5)) ≤ B := linkEnd_le _ _ hf.2.1 fun l hl => (hf'.2.2.2.2 l hl).2.2
        have hp := hpass.slideBeforePlane T hlab (t := !s) hf' hd (ℓA := V.ℓ) (nA := V.n) (rB := V.r)
          (y₁ := V.y₁) (y₂ := V.y₂) (ym := sweepName base (k+1) 0)
          (hin := (passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn).hostIn)
          (hmid := vIn) (hout := uIn) (bin := V.bin) (bout := V.bout) (b₀ := sweepName base (k+1) 1)
          (g := sweepName base (k+1) 2) (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | assumption | exact hf'.2.2.1) Vo
        have hj := hp.junctionAfter h5 (label := T.strip f.shore)
          (legIn := linkEnd f.leg (passLinks rest f.links (sweepName base k 3) (sweepName base k 4)
            (sweepName base k 5))) (yIn := sweepName base (k+1) 0) (y := V.y₂) (legOut := sweepName base (k+1) 2)
          (yo := sweepName base k 0) (e₀ := e₀) (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | assumption | exact (hlab.2 _).1)
        refine ih (k+2) _ _ U { V with y₂ := sweepName base (k+1) 0 } uIn _ ?_ ?_ hj ?_ hU (hV.with_y₂ l₀) huIn
          hf'.2.2.1 hW
        · rw [shiftPath_length, List.length_map]
          omega
        · rw [sum_shiftPath (fun n => n + 2), sum_renameLeaf (fun n => n + 2)]
          omega
        · exact shiftPath_renameLeaf_numbers hf.2.2.1 hf.2.2.2.1 hσ hrest

/-- **The preparation of the black bigon move keeps the numbers below `B`** when `B` is above the labels and the
decoders of the table, the slots of the steps up to six and the program after the preparation. -/
theorem tag1Prepare (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    (hdec : ∀ t, ∀ l ∈ T.decoders t, l ≤ B) {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bb : M.BlackBigonAt d) {b J : ℕ}
    (hs : ∀ k ≤ 6, ∀ j ≤ J, sweepName b k j ≤ B)
    (hJ : 2 * ((fringe d).map fun f => f.links.length + 2).sum + 2 * (tag1OthersX M legs root d).length +
      2 * (tag1OthersY M legs root d).length + 6 ≤ J)
    (hW : (T.tag1Prepare M hostIn legs root stem fringe d b s.1).1.length ≤ B) :
    MacroState.NumbersBelow B (T.tag1Prepare M hostIn legs root stem fringe d b s.1, s.2) := by
  have hm : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ B := fun e he => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact (h.2.1 r hr).1
  have NB : NamesBelow M B ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  obtain ⟨-, inB, -⟩ := blackBigon_darts T s.1 hostIn legs physical old root stem fringe W d bb
  have hd := inB d (by simp)
  have he := inB (M.face d) (by simp)
  have hbx := inB (M.rotBefore (M.pair (M.face d))) (by simp)
  have hay := inB (M.rot (M.rot (M.face d))) (by simp)
  have hleaves : ∀ f ∈ fringe d, LeafNamesLe B f ∧ f.decoder ≤ B := fun f hf =>
    ⟨NB.fringe d hd f hf, hdec _ _ (W.leaves d hd f hf).1⟩
  have hosx : ∀ o ∈ tag1OthersX M legs root d, o ≤ B := fun o ho =>
    NB.legs d hd o ((rotateAt_perm _ _).subset (List.mem_of_mem_tail (List.mem_of_mem_dropLast ho)))
  have hosy : ∀ o ∈ tag1OthersY M legs root d, o ≤ B := fun o ho =>
    NB.legs _ he o ((rotateAt_perm _ _).subset (List.mem_of_mem_drop ho))
  have he₀ : s.1.1.length ≤ B :=
    (T.progExtends_tag1Prepare M hostIn legs root stem fringe d b s.1).length_le.trans hW
  have hO := length_leafOld_le_sum (fringe d)
  have hσ : ∀ e, passName b 0 5 ((fringe d).flatMap leafOld) e ≤ B := fun e => by
    unfold passName
    have := List.idxOf_le_length (l := (fringe d).flatMap leafOld) (a := e)
    exact hs 0 (by omega) _ (by omega)
  dsimp only [ReplayTable.tag1Prepare] at hW ⊢
  -- the empty word and the two COPY nodes before the bare corners
  have n₀ : MacroState.NumbersBelow B (s.1.extendWords [.empty], s.2) := h.extendWords fun nd hnd => by
    rw [List.mem_singleton] at hnd
    subst hnd
    simp only [wordNodeCode]
    omega
  have n₁ := n₀.insertHostCopy T hlab.1 (hlab.2 (M.shore d)).2 (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (NB.names _ hbx).1
    · exact NB.hostIn _ hbx
    · exact (NB.names _ hbx).2
    · exact hs 0 (by omega) 3 (by omega))
  have n₂ := n₁.insertHostCopy T hlab.1 (hlab.2 (M.shore (M.face d))).2 (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (NB.names _ hay).1
    · exact NB.hostIn _ hay
    · exact (NB.names _ hay).2
    · exact hs 0 (by omega) 4 (by omega))
  have n₃ := (n₂.permCopy T hlab.1 (l := legs (M.vertex d)) (l' := rotateAt (root d) (legs (M.vertex d)))
    fun x hx => NB.legs d hd x ((rotateAt_perm _ _).subset hx)).permCopy T hlab.1
    (l := legs (M.vertex (M.face d))) (l' := rotateAt (root (M.face d)) (legs (M.vertex (M.face d))))
    fun x hx => NB.legs _ he x ((rotateAt_perm _ _).subset hx)
  -- the programs of the steps are prefixes of the program after the preparation
  have w₇ := (T.progExtends_sideBY _ _ _ _ _ _ _ _ _).length_le.trans hW
  have w₆ := (T.progExtends_sideA _ _ _ _ _ _ _ _).length_le.trans w₇
  have w₅ := (T.progExtends_sideBX _ _ _ _ _ _ _ _ _).length_le.trans w₆
  have w₄ := (T.progExtends_sideA _ _ _ _ _ _ _ _).length_le.trans w₅
  -- the pass of the corner of `d`
  have n₄ : MacroState.NumbersBelow B (T.passOpt (T.permCopy (T.permCopy (T.insertHostCopy (T.insertHostCopy
      (s.1.extendWords [.empty]) (T.L.corner (M.shore d)) (legName (M.name (M.rotBefore (M.pair (M.face d)))))
      (hostIn (M.rotBefore (M.pair (M.face d)))) (hostName (M.name (M.rotBefore (M.pair (M.face d)))))
      (sweepName b 0 3)) (T.L.corner (M.shore (M.face d))) (legName (M.name (M.rot (M.rot (M.face d)))))
      (hostIn (M.rot (M.rot (M.face d)))) (hostName (M.name (M.rot (M.rot (M.face d))))) (sweepName b 0 4))
      (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d)))) (legs (M.vertex (M.face d)))
      (rotateAt (root (M.face d)) (legs (M.vertex (M.face d))))) (M.shore d)
      (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (linkEnd (root d) (stem d)) (hostIn d)
      (hostIn (M.face d)) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) s.1.1.length,
      s.2) := by
    by_cases hnil : fringe d = []
    · simp only [ReplayTable.passOpt, hnil, ↓reduceIte]
      exact n₃
    · refine n₃.passOpt T h5 hlab (fun x hx => ?_) hleaves hσ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact linkEnd_le _ _ (NB.root d hd) fun l hl => (NB.stem d hd l hl).2.2
        · exact NB.hostIn d hd
        · exact NB.hostIn _ he
        · exact (NB.names d hd).2
        · exact hs 0 (by omega) 0 (by omega)
        · exact hs 0 (by omega) 1 (by omega)
        · exact hs 0 (by omega) 2 (by omega)
        · exact he₀
      · refine le_trans (le_of_eq ?_) w₄
        simp only [ReplayTable.passOpt, hnil, ↓reduceIte, ReplayTable.passStep]
        rfl
  -- the preparation of the two endpoints
  have hLa : LinksBelow B (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) :=
    fun l hl => by
      unfold passLinks at hl
      split_ifs at hl
      · exact NB.stem d hd l hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact NB.stem d hd l hl
        · rw [List.mem_singleton] at hl
          rw [hl]
          exact ⟨hs 0 (by omega) 1 (by omega), hs 0 (by omega) 2 (by omega), hs 0 (by omega) 0 (by omega)⟩
  have n₅ := n₄.sideA T h5 hlab.1 (hlab.2 _).1 (NB.root d hd) he₀ (fun o ho => by
      rcases List.mem_append.mp ho with ho | ho
      · exact hosx o ho
      · rw [List.mem_singleton.mp ho]
        exact NB.root _ hbx) hLa (fun j hj => by
      simp only [List.length_append, List.length_singleton] at hj
      exact ⟨hs 1 (by omega) j (by omega), hs 2 (by omega) j (by omega)⟩) w₅
  have n₆ := n₅.sideBX T h5 hlab.1 (hlab.2 _).1 (linkEnd_le _ _ (NB.root d hd) fun l hl => (hLa l hl).2.2)
    (hs 2 (by omega) 1 (by omega)) he₀ (fun o ho => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ho)
      exact (clearChain_triplesBelow (os := (tag1OthersX M legs root d).reverse) (i := 2)
        (fun o h => hosx o (List.mem_reverse.mp h)) (fun j hj => hs 2 (by omega) j hj)
        (by rw [List.length_reverse]; omega) t' ht').2.1) (fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨hs 2 (by omega) 0 (by omega), hs 2 (by omega) 2 (by omega), NB.root _ hbx⟩
      · exact NB.stem _ hbx l hl) (fun j hj => by
      simp only [List.length_reverse, List.length_map, length_clearChain] at hj
      exact hs 3 (by omega) j (by omega)) w₆
  have n₇ := n₆.sideA T h5 hlab.1 (hlab.2 _).1 (NB.root _ he) he₀ (fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact NB.root _ hay
      · exact hosy o ho) (fun l hl => NB.stem _ he l hl) (fun j hj => by
      simp only [List.length_cons] at hj
      exact ⟨hs 4 (by omega) j (by omega), hs 5 (by omega) j (by omega)⟩) w₇
  exact n₇.sideBY T h5 hlab.1 (hlab.2 _).1 (linkEnd_le _ _ (NB.root _ he) fun l hl => (NB.stem _ he l hl).2.2)
    (hs 5 (by omega) _ (by omega)) he₀ (fun o ho => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ho)
      exact (clearChain_triplesBelow (os := (tag1OthersY M legs root d).reverse) (i := 0)
        (fun o h => hosy o (List.mem_reverse.mp h)) (fun j hj => hs 5 (by omega) j hj)
        (by rw [List.length_reverse]; omega) t' ht').2.1) (fun l hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨hs 5 (by omega) _ (by omega), hs 5 (by omega) _ (by omega), NB.root _ hay⟩
      · exact NB.stem _ hay l hl) (fun j hj => by
      simp only [List.length_reverse, List.length_map, length_clearChain] at hj
      exact hs 6 (by omega) j (by omega)) hW

/-- **The black bigon move keeps the numbers below `B`** when `B` is above the labels and the decoders of the table, the
slots of the move and the program after the move. -/
theorem tag1Write (h : s.NumbersBelow B) (h5 : 5 ≤ B) (hlab : T.L.copy ≤ B ∧ ∀ t, T.strip t ≤ B ∧ T.L.corner t ≤ B)
    (hdec : ∀ t, ∀ l ∈ T.decoders t, l ≤ B) {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bb : M.BlackBigonAt d) {b K J : ℕ}
    (hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < b) (hs : ∀ k ≤ K, ∀ j ≤ J, sweepName b k j ≤ B)
    (hK : 10 + 2 * (tag1Interval M hostIn fringe d b).length ≤ K)
    (hJ : 4 * ((tag1Interval M hostIn fringe d b).map fun f => f.links.length + 2).sum +
      4 * tag1PrepCount M legs root stem fringe d ≤ J)
    (hW : (T.tag1Write M hostIn legs root stem fringe d b s.1).1.length ≤ B) :
    MacroState.NumbersBelow B (T.tag1Write M hostIn legs root stem fringe d b s.1, s.2) := by
  have hm : ∀ e ∈ s.1.2.1.map Prod.fst, e ≤ B := fun e he => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact (h.2.1 r hr).1
  have NB : NamesBelow M B ⟨s.1, hostIn, legs, root, stem, fringe, [], fun _ => 0⟩ :=
    W.namesBelow hm _ hm rfl rfl rfl rfl rfl
  obtain ⟨-, inB, -⟩ := blackBigon_darts T s.1 hostIn legs physical old root stem fringe W d bb
  have hd := inB d (by simp)
  have he := inB (M.face d) (by simp)
  have hbx := inB (M.rotBefore (M.pair (M.face d))) (by simp)
  have hay := inB (M.rot (M.rot (M.face d))) (by simp)
  have hrx := W.tag1_hrx bb
  have hry := W.tag1_hry bb
  have hY : ((fringe d).map fun f => f.links.length + 2).sum + (tag1OthersX M legs root d).length +
      (tag1OthersY M legs root d).length + 20 ≤ tag1PrepCount M legs root stem fringe d := by
    unfold tag1PrepCount
    omega
  have hO := length_leafOld_le_sum (fringe d)
  have he₀ : s.1.1.length ≤ B := (T.progExtends_tag1Write M hostIn legs root stem fringe d b s.1).length_le.trans hW
  -- the leaves of the interval
  have hint := tag1Interval_leafNames M hostIn fringe d b (NB.hostIn d hd) (NB.names d hd).2
    (fun f hf => NB.fringe d hd f hf) (fun f hf => NB.fringe _ he f hf) (fun j hj => hs 0 (by omega) j hj)
    (J := J) (by omega)
  have decI := T.tag1Interval_decoders M hostIn fringe d b (fun f hf => (W.leaves d hd f hf).1)
    (fun f hf => (W.leaves _ he f hf).1)
  have hfs : ∀ f ∈ tag1Interval M hostIn fringe d b, LeafNamesLe B f ∧ f.decoder ≤ B :=
    fun f hf => ⟨hint f hf, hdec _ _ (decI f hf)⟩
  -- the two endpoints
  have hosx : ∀ o ∈ tag1OthersX M legs root d, o ≤ B := fun o ho =>
    NB.legs d hd o ((rotateAt_perm _ _).subset (List.mem_of_mem_tail (List.mem_of_mem_dropLast ho)))
  have hosy : ∀ o ∈ tag1OthersY M legs root d, o ≤ B := fun o ho =>
    NB.legs _ he o ((rotateAt_perm _ _).subset (List.mem_of_mem_drop ho))
  have hLa : ∀ l ∈ passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2),
      l.2.2.1 ≤ B := fun l hl => by
    unfold passLinks at hl
    split_ifs at hl
    · exact (NB.stem d hd l hl).2.2
    · rcases List.mem_append.mp hl with hl | hl
      · exact (NB.stem d hd l hl).2.2
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact hs 0 (by omega) 0 (by omega)
  have hV : (tag1SideX M legs root stem fringe d b).NumbersBelow B := by
    intro x hx
    simp only [tag1SideX, List.mem_cons, List.length_reverse, List.length_map, length_clearChain] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
    · exact hs 3 (by omega) _ (by omega)
    · exact linkEnd_le _ _ (NB.root _ hbx) fun l hl => (NB.stem _ hbx l hl).2.2
    · exact linkEnd_le _ _ (NB.root d hd) hLa
    · exact hs 3 (by omega) _ (by omega)
    · exact hs 3 (by omega) _ (by omega)
    · exact hs 0 (by omega) 3 (by omega)
    · exact (NB.names _ hbx).2
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact (clearChain_triplesBelow (os := (((clearChain b 2 (tag1OthersX M legs root d).reverse 2).map
        (·.2.1)).reverse).reverse) (i := 0) (fun o ho => by
          obtain ⟨t'', ht'', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_reverse.mp ho))
          exact (clearChain_triplesBelow (os := (tag1OthersX M legs root d).reverse) (i := 2)
            (fun o h => hosx o (List.mem_reverse.mp h)) (fun j hj => hs 2 (by omega) j hj)
            (by rw [List.length_reverse]; omega) t'' ht'').2.1) (fun j hj => hs 3 (by omega) j hj)
        (by simp only [List.length_reverse, List.length_map, length_clearChain]; omega) t' ht').2.1
  have hU : (tag1SideY M legs root stem d b).NumbersBelow B := by
    intro x hx
    simp only [tag1SideY, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
    · exact hs 6 (by omega) 1 (by omega)
    · exact linkEnd_le _ _ (NB.root _ hay) fun l hl => (NB.stem _ hay l hl).2.2
    · exact linkEnd_le _ _ (NB.root _ he) fun l hl => (NB.stem _ he l hl).2.2
    · exact hs 6 (by omega) 0 (by omega)
    · exact hs 6 (by omega) 2 (by omega)
    · exact hs 0 (by omega) 4 (by omega)
    · exact (NB.names _ hay).2
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact (clearChain_triplesBelow (os := (((clearChain b 5 (tag1OthersY M legs root d).reverse 0).map
        (·.2.1)).reverse).reverse) (i := 2) (fun o ho => by
          obtain ⟨t'', ht'', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_reverse.mp ho))
          exact (clearChain_triplesBelow (os := (tag1OthersY M legs root d).reverse) (i := 0)
            (fun o h => hosy o (List.mem_reverse.mp h)) (fun j hj => hs 5 (by omega) j hj)
            (by rw [List.length_reverse]; omega) t'' ht'').2.1) (fun j hj => hs 6 (by omega) j hj)
        (by simp only [List.length_reverse, List.length_map, length_clearChain]; omega) t' ht').2.1
  have hvIn : passIn (fringe d) (hostIn d) (hostName (M.name d)) ≤ B := by
    unfold passIn
    split_ifs
    · exact NB.hostIn d hd
    · exact (NB.names d hd).2
  obtain ⟨hEU, hEV⟩ := sweepEnd_numbersBelow (M.shore (M.face d)) b K J hs
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) hU hV
  obtain ⟨-, eU, -, eV⟩ := sweepEnd_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨c₁, c₂, -⟩ := T.tag1Merge_data M s.1 hostIn legs physical old root stem fringe W d bb b hb T.matesOn_old
    hrx hry
  dsimp only [ReplayTable.tag1Write] at hW ⊢
  have hWC := (progExtends_mergeRegion (progExtends_mergeRegion (ProgExtends.refl _) _ _ _) _ _ _).length_le.trans hW
  have wS := (T.progExtends_closeFace _ _ _ _ _ _ _ _ _).length_le.trans hWC
  have wP := (T.progExtends_sweep _ _ _ _ _ _ _ _ _ _ _).length_le.trans wS
  have nP := h.tag1Prepare T h5 hlab hdec W bb (J := J) (fun k hk j hj => hs k (by omega) j hj) (by omega) wP
  have nS := nP.sweep T (M.shore (M.face d)) b s.1.1.length K J h5 hlab he₀ hs
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) _
    (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) (by omega) (by omega) hfs hU hV (NB.hostIn _ he) hvIn wS
  have nC := nS.closeFace T h5 hlab.1 (fun t => (hlab.2 t).1) he₀ hEU hEV (fun j hj => by
      rw [eU, eV, tag1SideX_others_length, tag1SideY_others_length] at hj
      exact ⟨hs _ (by omega) j (by omega), hs _ (by omega) j (by omega)⟩) hWC
  have p₁ := (nC.2.2.1 _ c₁).2.2
  have p₂ := (nC.2.2.1 _ c₂).2.2
  refine (nC.mergeRegion fun p hp => ?_).mergeRegion fun p hp => ?_
  · rw [List.mem_singleton] at hp
    subst hp
    exact p₁ (_, false) List.mem_cons_self
  · rw [List.mem_singleton] at hp
    subst hp
    exact p₂ (_, false) List.mem_cons_self

end MacroState.NumbersBelow

end SymPlGH.Record.Direct
