module

public import SymPlGH.Even.Direct.White.WhitePetalHyps
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextAChains

/-!
# The chain of the loop after the loop passage

See Section 14. When the leg of `P_i` is the last
leg read from the root of `P_j` and the petal is not bare, the drawing after the loop passage consists of the chain of
strips of the loop (`petalLoopLeg`, `petalLoopLinks`: the cleared strip of the stem of `P_j` on the leg of `P_i`, the
stem of `P_i` and the strip of the pass) and the rest; the legs and `Y` ribbons of the chain are distinct, the legs carry
the strand letter, and the two `Y` ribbons of every strip carry one old word based at the source one
(`PetalConnectHyps.loop`).

* `PetalConnectHyps.newWords`, `PetalConnectHyps.loop`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {m : Macro} {s : Bool} {rx : ℕ}
  {Lx : List StripLink} {ax hx : ℕ} {fs : List FringeLeaf} {bx rb : ℕ} {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ}
  {σ : ℕ → ℕ} {g B B' : ℕ} {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ} {X₀ : List MacroVertex}

/-- **The words of the ribbons created by the loop passage** (Section 14): the new leg of the pass and the new
legs of the clearing carry the strand letter, the bundles of the pass the concatenated word of the crossings of the
path, the bundles and middles of the clearing the concatenated word of the crossings of the cleared stem, and a
renamed old ribbon of a passed leaf the word of its original. -/
theorem PetalConnectHyps.newWords (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀) :
    let mC := T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀
    (∀ e ∈ mC.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst → macroWord mC e = macroWord m e) ∧
    (g ∈ mC.2.1.map Prod.fst → macroWord mC g = [(T.L.strand s,false)]) ∧
    (∀ e ∈ tb.map (·.2.1), Lb ≠ [] → e ∈ mC.2.1.map Prod.fst → macroWord mC e = [(T.L.strand s,false)]) ∧
    (∀ e, e = B ∨ e = B' → e ∈ mC.2.1.map Prod.fst → macroWord mC e = crossWord (macroWord m) (pathCrossings fs)) ∧
    (∀ e, e = Bc ∨ e = Bc' ∨ e ∈ chainMiddles tb → Lb ≠ [] → e ∈ mC.2.1.map Prod.fst →
      macroWord mC e = crossWord (macroWord m) (chainCross Lb)) ∧
    (∀ e' ∈ fs.flatMap leafOld, σ e' ∈ mC.2.1.map Prod.fst → macroWord mC (σ e') = macroWord m e') := by
  intro mC
  obtain ⟨-,wv⟩ := H.words
  have FA := List.nodup_append.mp H.fresh
  have FP := List.nodup_append.mp FA.1
  have FC := FA.2.1
  have out : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb)),
      x ∉ m.2.1.map Prod.fst := H.freshOut
  have outP : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst := fun x hx' =>
    out x (List.mem_append_left _ hx')
  have outC : ∀ x ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb), x ∉ m.2.1.map Prod.fst := fun x hx' =>
    out x (List.mem_append_right _ hx')
  have newOut : ∀ e w, T.petalConnectNew m s fs Lb σ g B B' tb Bc Bc' e w → e ∉ m.2.1.map Prod.fst := by
    intro e w h
    rcases h with ⟨e',he',rfl,-⟩ | ⟨h | ⟨-,h⟩,-⟩ | ⟨h,-⟩ | ⟨-,h,-⟩
    · exact outP _ (List.mem_append_left _ (List.mem_map_of_mem he'))
    · exact outP _ (by simp [h])
    · exact outC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    · rcases h with rfl | rfl <;> exact outP _ (by simp)
    · rcases h with rfl | rfl | h
      · exact outC _ List.mem_cons_self
      · exact outC _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact outC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
  -- a pass name is no clearing name
  have PC : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], ∀ y ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb),
      x ≠ y := FA.2.2
  have σg : ∀ e' ∈ fs.flatMap leafOld, σ e' ≠ g := fun e' he' h =>
    FP.2.2 _ (List.mem_map_of_mem he') g (by simp) h
  have σB : ∀ e' ∈ fs.flatMap leafOld, σ e' ≠ B ∧ σ e' ≠ B' := fun e' he' =>
    ⟨fun h => FP.2.2 _ (List.mem_map_of_mem he') B (by simp) h,
      fun h => FP.2.2 _ (List.mem_map_of_mem he') B' (by simp) h⟩
  have gBB : g ≠ B ∧ g ≠ B' ∧ B ≠ B' := by
    have := FP.2.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true] at this
    exact ⟨this.1.1,this.1.2,this.2⟩
  have C := List.nodup_cons.mp FC
  have C' := List.nodup_cons.mp C.2
  have CL := List.nodup_append.mp C'.2
  refine ⟨fun e he' he => wv.keep_old newOut he' he,fun hg => ?_,fun e he hL he' => ?_,fun e he he' => ?_,
    fun e he hL he' => ?_,fun e' he' hσ => ?_⟩
  · have gOut : g ∉ m.2.1.map Prod.fst := outP g (by simp)
    rcases wv.of_new hg gOut with ⟨e',he',h,-⟩ | ⟨-,hw⟩ | ⟨h,-⟩ | ⟨-,h,-⟩
    · exact absurd h.symm (σg e' he')
    · exact hw
    · rcases h with h | h
      · exact absurd h gBB.1
      · exact absurd h gBB.2.1
    · exact absurd (by rcases h with h | h | h <;> [exact h ▸ List.mem_cons_self;
        exact h ▸ List.mem_cons_of_mem _ List.mem_cons_self;
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))])
        (fun hm => PC g (by simp) g hm rfl)
  · have eOut : e ∉ m.2.1.map Prod.fst :=
      outC e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ he)))
    have eC : e ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ he))
    rcases wv.of_new he' eOut with ⟨e',he'',rfl,-⟩ | ⟨-,hw⟩ | ⟨h,-⟩ | ⟨-,h,-⟩
    · exact absurd rfl (PC _ (List.mem_append_left _ (List.mem_map_of_mem he'')) _ eC)
    · exact hw
    · rcases h with rfl | rfl <;> exact absurd rfl (PC _ (by simp) _ eC)
    · rcases h with rfl | rfl | h
      · exact absurd (List.mem_cons_of_mem _ (List.mem_append_left _ he)) C.1
      · exact absurd (List.mem_append_left _ he) C'.1
      · exact absurd rfl (CL.2.2 e he e h)
  · have eP : e ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'] := by rcases he with rfl | rfl <;> simp
    have eOut : e ∉ m.2.1.map Prod.fst := outP e eP
    rcases wv.of_new he' eOut with ⟨e',he'',rfl,-⟩ | ⟨h,-⟩ | ⟨-,hw⟩ | ⟨-,h,-⟩
    · rcases he with h | h
      · exact absurd h (σB e' he'').1
      · exact absurd h (σB e' he'').2
    · rcases h with h | ⟨-,h⟩
      · rcases he with h' | h'
        · exact absurd (h.symm.trans h') gBB.1
        · exact absurd (h.symm.trans h') gBB.2.1
      · exact absurd rfl (PC e eP e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
    · exact hw
    · have : e ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb) := by
        rcases h with rfl | rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      exact absurd rfl (PC e eP e this)
  · have eC : e ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb) := by
      rcases he with rfl | rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
    have eOut : e ∉ m.2.1.map Prod.fst := outC e eC
    rcases wv.of_new he' eOut with ⟨e',he'',rfl,-⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨-,-,hw⟩
    · exact absurd rfl (PC _ (List.mem_append_left _ (List.mem_map_of_mem he'')) _ eC)
    · rcases h with rfl | ⟨-,h⟩
      · exact absurd rfl (PC _ (by simp) _ eC)
      · rcases he with rfl | rfl | h'
        · exact absurd (List.mem_cons_of_mem _ (List.mem_append_left _ h)) C.1
        · exact absurd (List.mem_append_left _ h) C'.1
        · exact absurd rfl (CL.2.2 e h e h')
    · rcases h with rfl | rfl <;> exact absurd rfl (PC _ (by simp) _ eC)
    · exact hw
  · have eP : σ e' ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'] := List.mem_append_left _ (List.mem_map_of_mem he')
    have eOut : σ e' ∉ m.2.1.map Prod.fst := outP _ eP
    rcases wv.of_new hσ eOut with ⟨e'',he'',h,hw⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨-,h,-⟩
    · -- the renaming is injective on the old ribbons of the passed leaves
      have inj := (List.nodup_map_iff_inj_on (FP.1.of_map σ)).mp FP.1
      rw [hw,inj e'' he'' e' he' h.symm]
    · rcases h with h | ⟨-,h⟩
      · exact absurd h (σg e' he')
      · exact absurd rfl (PC _ eP _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
    · rcases h with h | h
      · exact absurd h (σB e' he').1
      · exact absurd h (σB e' he').2
    · have : σ e' ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb) := by
        rcases h with h | h | h
        · rw [h]; exact List.mem_cons_self
        · rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      exact absurd rfl (PC _ eP _ this)

/-- **The chain of the loop after the loop passage** (Lemma 14.11): when the leg of `P_i` is the last leg read from the
root of `P_j` and the petal is not bare, the drawing is the chain of the loop and the rest; the chain is not empty, its
legs and `Y` ribbons are distinct, its legs carry the strand letter and the two `Y` ribbons of each strip one old word
based at the source one. -/
theorem PetalConnectHyps.loop {Ob₁ : List ℕ}
    (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀) (order : Ob = Ob₁ ++ [rx])
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (nb : ¬PetalBare fs Lx Lb) :
    let mC := T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀
    mC.2.2.Perm (linkNodes (T.strip s) (petalLoopLeg rx Lb tb) (petalLoopLinks rx Lx fs Lb tb g B B' Bc) ++
        (X₀ ++ T.petalLoopRest m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀)) ∧
      petalLoopLinks rx Lx fs Lb tb g B B' Bc ≠ [] ∧
      (linkLegs (petalLoopLeg rx Lb tb) (petalLoopLinks rx Lx fs Lb tb g B B' Bc) ++
        chainYs (petalLoopLinks rx Lx fs Lb tb g B B' Bc)).Nodup ∧
      ChainWords (macroWord mC) T.oldLetters T.letterPath (T.L.strand s) (petalLoopLeg rx Lb tb)
        (petalLoopLinks rx Lx fs Lb tb g B B' Bc) := by
  subst order
  intro mC
  have permL := T.petalLoopNodes_perm m s rx Lx ax hx fs bx rb Ob₁ Lb hb σ g B B' tb Bc Bc' e₀ nb H.tbO
  set la := petalLoopLeg rx Lb tb with hla
  set links := petalLoopLinks rx Lx fs Lb tb g B B' Bc with hlinks
  set w₁ := (tb.map (·.2.2)).headD Bc with hw₁
  obtain ⟨-,wfC,nodesC⟩ := H.spec mates
  obtain ⟨-,-,namesX,namesB,-,-,-,-,-,-,-⟩ := H.names
  obtain ⟨keep,wg,wtb,wBB,wC,-⟩ := H.newWords
  have nodes : mC.2.2.Perm (linkNodes (T.strip s) la links ++
      (X₀ ++ T.petalLoopRest m s rx Lx ax hx fs bx rb (Ob₁ ++ [rx]) Lb hb σ g B B' tb Bc Bc' e₀)) := by
    refine nodesC.trans ((permL.append_left X₀).trans ?_)
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append]
    omega
  have tbne : tb ≠ [] := by
    intro h
    have := H.tbO
    rw [h] at this
    simp at this
  have notBare : fs ≠ [] ∨ Lx ≠ [] ∨ Lb ≠ [] := by
    by_contra h
    simp only [not_or,not_not] at h
    exact nb ⟨h.1,h.2.1,h.2.2⟩
  have ne : links ≠ [] := by
    rw [hlinks]
    unfold petalLoopLinks passLinks
    by_cases hLb : Lb = []
    · rcases notBare with h | h | h
      · simp [hLb,h]
      · by_cases hfs : fs = []
        · simp [hLb,hfs,h]
        · simp [hLb,hfs]
      · exact absurd hLb h
    · simp [hLb]
  -- the fresh names
  have FA := List.nodup_append.mp H.fresh
  have FP := List.nodup_append.mp FA.1
  have C := List.nodup_cons.mp FA.2.1
  have C' := List.nodup_cons.mp C.2
  have CL := List.nodup_append.mp C'.2
  have PC : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], ∀ y ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb),
      x ≠ y := FA.2.2
  obtain ⟨t₀,tb',htb⟩ : ∃ t₀ tb', tb = t₀ :: tb' := by
    cases h : tb with
    | nil => exact absurd h tbne
    | cons t₀ tb' => exact ⟨t₀,tb',rfl⟩
  have laMem : Lb ≠ [] → la ∈ tb.map (·.2.1) := by
    intro hLb
    have e : la = (tb.map (·.2.1)).getLastD rx := by rw [hla]; simp [petalLoopLeg,hLb]
    rw [e,htb,List.map_cons]
    exact getLastD_mem_cons _ _ _
  have w₁Mem : w₁ = Bc' ∨ w₁ ∈ chainMiddles tb := by
    have hm : w₁ ∈ tb.map (·.2.2) := by rw [hw₁,htb]; simp
    have := chainOuts_mem Bc tb w₁ hm
    rw [H.tbOut] at this
    rcases List.mem_append.mp this with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_singleton.mp h)
  have chainYs_cons : ∀ (l : StripLink) (L : List StripLink), chainYs (l :: L) = l.1 :: l.2.1 :: chainYs L := by
    intro l L; simp [chainYs]
  have chainYs_snoc : ∀ (L : List StripLink) (l : StripLink), chainYs (L ++ [l]) = chainYs L ++ [l.1,l.2.1] := by
    intro L l; simp [chainYs,List.flatMap_append]
  -- the legs and `Y` ribbons of the chain: those of the stem of `P_i` and the created ones
  have shape : (linkLegs la links ++ chainYs links).Perm ((linkLegs rx Lx ++ chainYs Lx) ++
      ((if fs = [] then [] else [g,B,B']) ++ (if Lb = [] then [] else [la,Bc,w₁]))) := by
    by_cases hLb : Lb = []
    · have e₁ : la = rx := by rw [hla]; simp [petalLoopLeg,hLb]
      have e₂ : links = passLinks fs Lx g B B' := by rw [hlinks]; simp [petalLoopLinks,hLb]
      rw [e₁,e₂]
      unfold passLinks
      by_cases hfs : fs = []
      · simp [hfs,hLb]
      · simp only [hfs,hLb,↓reduceIte,linkLegs_append_single,chainYs_snoc,List.append_nil]
        rw [List.perm_iff_count]; intro v
        simp only [List.count_append,List.count_cons,List.count_nil]
        omega
    · have e₂ : links = (Bc,w₁,rx,false) :: passLinks fs Lx g B B' := by
        rw [hlinks,hw₁]; simp [petalLoopLinks,hLb]
      rw [e₂]
      unfold passLinks
      by_cases hfs : fs = []
      · simp only [hfs,hLb,↓reduceIte,linkLegs,chainYs_cons,List.nil_append]
        rw [List.perm_iff_count]; intro v
        simp only [List.count_append,List.count_cons,List.count_nil]
        omega
      · simp only [hfs,hLb,↓reduceIte,linkLegs,chainYs_cons,linkLegs_append_single,chainYs_snoc]
        rw [List.perm_iff_count]; intro v
        simp only [List.count_append,List.count_cons,List.count_nil]
        omega
  have legsShape : ∀ e ∈ linkLegs la links, e ∈ linkLegs rx Lx ∨ (fs ≠ [] ∧ e = g) ∨ (Lb ≠ [] ∧ e = la) := by
    intro e he
    by_cases hLb : Lb = []
    · have e₁ : la = rx := by rw [hla]; simp [petalLoopLeg,hLb]
      have e₂ : links = passLinks fs Lx g B B' := by rw [hlinks]; simp [petalLoopLinks,hLb]
      rw [e₁,e₂] at he
      unfold passLinks at he
      split_ifs at he with hfs
      · exact Or.inl he
      · rw [linkLegs_append_single] at he
        rcases List.mem_append.mp he with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hfs,List.mem_singleton.mp h⟩)
    · have e₂ : links = (Bc,w₁,rx,false) :: passLinks fs Lx g B B' := by
        rw [hlinks,hw₁]; simp [petalLoopLinks,hLb]
      rw [e₂] at he
      simp only [linkLegs,List.mem_cons] at he
      rcases he with h | he
      · exact Or.inr (Or.inr ⟨hLb,h⟩)
      · unfold passLinks at he
        split_ifs at he with hfs
        · exact Or.inl he
        · rw [linkLegs_append_single] at he
          rcases List.mem_append.mp he with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨hfs,List.mem_singleton.mp h⟩)
  have linksShape : ∀ l ∈ links, l ∈ Lx ∨ (fs ≠ [] ∧ l = (B,B',g,true)) ∨ (Lb ≠ [] ∧ l = (Bc,w₁,rx,false)) := by
    intro l hl
    rw [hlinks] at hl
    unfold petalLoopLinks passLinks at hl
    by_cases hLb : Lb = []
    · simp only [hLb,↓reduceIte,List.nil_append] at hl
      split_ifs at hl with hfs
      · exact Or.inl hl
      · rcases List.mem_append.mp hl with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hfs,List.mem_singleton.mp h⟩)
    · simp only [hLb,↓reduceIte,List.singleton_append,List.mem_cons] at hl
      rcases hl with h | hl
      · exact Or.inr (Or.inr ⟨hLb,by rw [hw₁]; exact h⟩)
      · split_ifs at hl with hfs
        · exact Or.inl hl
        · rcases List.mem_append.mp hl with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨hfs,List.mem_singleton.mp h⟩)
  -- distinctness
  have rxOb : rx ∈ Ob₁ ++ [rx] := List.mem_append_right _ (List.mem_singleton_self _)
  have dis := List.disjoint_of_nodup_append (List.nodup_append.mp H.phys).1
  have rxTail : rx ∉ (linkLegs rx Lx).tail := fun h =>
    dis (List.mem_append_left _ rxOb) h
  have rxYs : rx ∉ chainYs Lx := fun h =>
    H.ysPhys rx (List.mem_append_left _ h) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      rxOb)))
  have ndOld : (linkLegs rx Lx ++ chainYs Lx).Nodup := by
    rw [linkLegs_eq_cons_tail,List.cons_append]
    refine List.nodup_cons.mpr ⟨fun h => ?_,H.ndx⟩
    rcases List.mem_append.mp h with h | h
    · exact rxTail h
    · exact rxYs h
  have gBB : [g,B,B'].Nodup := FP.2.1
  have ndNew : ((if fs = [] then [] else [g,B,B']) ++ (if Lb = [] then [] else [la,Bc,w₁])).Nodup := by
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · split_ifs
      · exact List.nodup_nil
      · exact gBB
    · split_ifs with hLb
      · exact List.nodup_nil
      · have laT := laMem hLb
        refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_singleton _⟩⟩
        · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
          refine ⟨fun h => C.1 (List.mem_cons_of_mem _ (List.mem_append_left _ (h ▸ laT))),fun h => ?_⟩
          rcases w₁Mem with h' | h'
          · exact C'.1 (List.mem_append_left _ (h.trans h' ▸ laT))
          · exact CL.2.2 la laT w₁ h' h
        · simp only [List.mem_singleton]
          intro h
          rcases w₁Mem with h' | h'
          · exact C.1 (by rw [h,h']; exact List.mem_cons_self)
          · exact C.1 (List.mem_cons_of_mem _ (List.mem_append_right _ (h ▸ h')))
    · intro x hx y hy exy
      subst exy
      by_cases hfs : fs = []
      · simp [hfs] at hx
      by_cases hLb : Lb = []
      · simp [hLb] at hy
      simp only [hfs,hLb,↓reduceIte] at hx hy
      · have hxP : x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'] := List.mem_append_right _ hx
        refine PC x hxP x ?_ rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (laMem hLb)))
        · exact List.mem_cons_self
        · rcases w₁Mem with h' | h'
          · rw [h']; exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h'))
  have newOut : ∀ x ∈ (if fs = [] then [] else [g,B,B']) ++ (if Lb = [] then [] else [la,Bc,w₁]),
      x ∉ m.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · split_ifs at hx
      · simp at hx
      · exact H.freshOut x (List.mem_append_left _ (List.mem_append_right _ hx))
    · split_ifs at hx with hLb
      · simp at hx
      · refine H.freshOut x (List.mem_append_right _ ?_)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (laMem hLb)))
        · exact List.mem_cons_self
        · rcases w₁Mem with h' | h'
          · rw [h']; exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h'))
  have nd : (linkLegs la links ++ chainYs links).Nodup := by
    refine shape.nodup_iff.mpr (List.nodup_append.mpr ⟨ndOld,ndNew,fun x hx y hy exy => ?_⟩)
    subst exy
    exact newOut x hy (namesX x hx)
  -- the ribbons of the chain are ribbons after the passage
  have subL : (linkNodes (T.strip s) la links).Subperm mC.2.2 :=
    (List.sublist_append_left _ _).subperm.trans nodes.symm.subperm
  have legIn : ∀ e ∈ linkLegs la links, e ∈ mC.2.1.map Prod.fst := fun e he =>
    mC.portList_mem wfC subL (linkLegs_mem_portList _ _ _ ne e he)
  have yIn : ∀ y ∈ chainYs links, y ∈ mC.2.1.map Prod.fst := fun y hy =>
    mC.portList_mem wfC subL ((linkNodes_portList (T.strip s) la links).symm.subset
      (List.mem_append_right _ (List.mem_append_right _ hy)))
  have lY : ∀ l ∈ links, l.1 ∈ chainYs links ∧ l.2.1 ∈ chainYs links := fun l hl =>
    ⟨List.mem_flatMap.mpr ⟨l,hl,by simp⟩,List.mem_flatMap.mpr ⟨l,hl,by simp⟩⟩
  -- the old words of the pass and of the clearing
  have leafOldWords : ∀ e ∈ fs.flatMap leafOld, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e) := by
    intro e he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    simp only [leafOld,List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨(H.shapes f hf).oldInput,H.inputsBased f hf⟩
    · obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp he
      obtain ⟨c₁,c₂,c₃⟩ := (H.shapes f hf).chain.2 l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
      rcases hel with rfl | rfl
      · exact ⟨c₂,c₃⟩
      · rw [c₁]; exact ⟨c₂,c₃⟩
  have crossPath : (∀ a ∈ crossWord (macroWord m) (pathCrossings fs), a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (crossWord (macroWord m) (pathCrossings fs)) := by
    have each : ∀ e ∈ (pathCrossings fs).map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
        PathChain T.letterPath 1 (macroWord m e) := fun e he =>
      leafOldWords e ((pathCrossings_perm fs).subset he)
    exact ⟨old_crossWord _ _ _ fun e he => (each e he).1,pathChain_crossWord _ _ _ fun e he => (each e he).2⟩
  have crossClear : (∀ a ∈ crossWord (macroWord m) (chainCross Lb), a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (crossWord (macroWord m) (chainCross Lb)) := by
    have each : ∀ e ∈ (chainCross Lb).map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
        PathChain T.letterPath 1 (macroWord m e) := by
      intro e he
      simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
      obtain ⟨l,hl,rfl⟩ := he
      obtain ⟨c₁,c₂,c₃⟩ := H.cwb.2 l hl
      rcases linkOuter_mem l with h | h <;> rw [h]
      · exact ⟨c₂,c₃⟩
      · rw [c₁]; exact ⟨c₂,c₃⟩
    exact ⟨old_crossWord _ _ _ fun e he => (each e he).1,pathChain_crossWord _ _ _ fun e he => (each e he).2⟩
  refine ⟨nodes,ne,nd,fun e he => ?_,fun l hl => ?_⟩
  · rcases legsShape e he with h | ⟨-,rfl⟩ | ⟨hLb,rfl⟩
    · rw [keep e (legIn e he) (namesX e (List.mem_append_left _ h))]
      exact H.cwx.1 e h
    · exact wg (legIn _ he)
    · exact wtb _ (laMem hLb) hLb (legIn _ he)
  · obtain ⟨y₁,y₂⟩ := lY l hl
    rcases linksShape l hl with h | ⟨-,rfl⟩ | ⟨hLb,rfl⟩
    · have m₁ : l.1 ∈ chainYs Lx := List.mem_flatMap.mpr ⟨l,h,by simp⟩
      have m₂ : l.2.1 ∈ chainYs Lx := List.mem_flatMap.mpr ⟨l,h,by simp⟩
      rw [keep _ (yIn _ y₁) (namesX _ (List.mem_append_right _ m₁)),
        keep _ (yIn _ y₂) (namesX _ (List.mem_append_right _ m₂))]
      exact H.cwx.2 l h
    · simp only at y₁ y₂ ⊢
      rw [wBB B (Or.inl rfl) (yIn _ y₁),wBB B' (Or.inr rfl) (yIn _ y₂)]
      exact ⟨rfl,crossPath.1,crossPath.2⟩
    · simp only at y₁ y₂ ⊢
      have hw : w₁ = Bc ∨ w₁ = Bc' ∨ w₁ ∈ chainMiddles tb := by
        rcases w₁Mem with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rw [wC Bc (Or.inl rfl) hLb (yIn _ y₁),wC w₁ hw hLb (yIn _ y₂)]
      exact ⟨rfl,crossClear.1,crossClear.2⟩

end ReplayTable

end SymPlGH.Record.Direct
