module

public import SymPlGH.Even.Direct.White.WhiteBigonChordSeg
public import SymPlGH.Even.Direct.BundleStep
public import SymPlGH.Even.Direct.WellFormedStep

/-!
# The writer of tag 3 on a white bigon read as one chord

See Section 14. The writer replaces the old region of the
chord together with the corners of the rest `Y₁` of the segment by the unfolded new region (`chord_seg_region`): the
summed ribbons of the old region leave the drawing; the input `w` of the interior, the interior, the host ribbon `c` and
the host ribbons of the segment enter again at their own addresses; every new leg of the segment enters at the address
of the leg its corner read, every new `Y` ribbon at the address of the word `W` (`tag3WriteChordSeg`). Its value is
`q⁻¹` times the value of the drawing (`tag3WriteChordSeg_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The new ribbons of the unfolded segment with their addresses: every new leg at the address of the leg its corner
read, every host ribbon at its own address, every `Y` ribbon at the address `aW` of the word. -/
def unfoldFresh (m : Macro) (aW : ℕ) : List SegTerm → List (ℕ × ℕ)
  | [] => []
  | [t] => [(t.ℓ,m.address t.r),(t.yo,aW)]
  | t :: t' :: ts => [(t.ℓ,m.address t.r),(t.x,m.address t.x),(t.yo,aW),(t.y,aW)] ++ unfoldFresh m aW (t' :: ts)

/-- The names of the fresh unfolded entries are the inner names of unfolding. -/
theorem unfoldFresh_fst (m : Macro) (aW : ℕ) : ∀ ts : List SegTerm, (unfoldFresh m aW ts).map Prod.fst = unfoldInner ts
  | [] => rfl
  | [_] => rfl
  | t :: t' :: ts => by
      simp only [unfoldFresh,unfoldInner,List.map_append,unfoldFresh_fst m aW (t' :: ts)]
      rfl

/-- Every new ribbon of the unfolded segment is a leg at the address of a leg read before, a host ribbon at its own
address, or a `Y` ribbon at the address of the word. -/
theorem mem_unfoldFresh (m : Macro) (aW : ℕ) : ∀ (ts : List SegTerm) (e a : ℕ), (e,a) ∈ unfoldFresh m aW ts →
    (∃ t ∈ ts, e = t.ℓ ∧ a = m.address t.r) ∨ (∃ t ∈ ts, e = t.x ∧ a = m.address t.x) ∨
      ((∃ t ∈ ts, e = t.yo ∨ e = t.y) ∧ a = aW)
  | [], _, _, h => absurd h List.not_mem_nil
  | [t], e, a, h => by
      simp only [unfoldFresh,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨t,List.mem_singleton_self _,rfl,rfl⟩
      · exact Or.inr (Or.inr ⟨⟨t,List.mem_singleton_self _,Or.inl rfl⟩,rfl⟩)
  | t :: t' :: ts, e, a, h => by
      rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨t,List.mem_cons_self,rfl,rfl⟩
        · exact Or.inr (Or.inl ⟨t,List.mem_cons_self,rfl,rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨t,List.mem_cons_self,Or.inl rfl⟩,rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨t,List.mem_cons_self,Or.inr rfl⟩,rfl⟩)
      · rcases mem_unfoldFresh m aW (t' :: ts) e a h with ⟨u,hu,h'⟩ | ⟨u,hu,h'⟩ | ⟨⟨u,hu,h'⟩,ha⟩
        · exact Or.inl ⟨u,List.mem_cons_of_mem _ hu,h'⟩
        · exact Or.inr (Or.inl ⟨u,List.mem_cons_of_mem _ hu,h'⟩)
        · exact Or.inr (Or.inr ⟨⟨u,List.mem_cons_of_mem _ hu,h'⟩,ha⟩)

/-- The `ℓ` and `yo` names of every term have fresh unfolded entries. -/
theorem mem_unfoldFresh_ℓyo (m : Macro) (aW : ℕ) : ∀ (ts : List SegTerm), ∀ t ∈ ts,
    (t.ℓ,m.address t.r) ∈ unfoldFresh m aW ts ∧ (t.yo,aW) ∈ unfoldFresh m aW ts
  | [], _, h => absurd h List.not_mem_nil
  | [t], u, hu => by rw [List.mem_singleton.mp hu]; simp [unfoldFresh]
  | t :: t' :: ts, u, hu => by
      rcases List.mem_cons.mp hu with h | hu
      · rw [h]; simp [unfoldFresh]
      · obtain ⟨h₁,h₂⟩ := mem_unfoldFresh_ℓyo m aW (t' :: ts) u hu
        exact ⟨List.mem_append_right _ h₁,List.mem_append_right _ h₂⟩

/-- The `x` and `y` names of every term but the last have fresh unfolded entries. -/
theorem mem_unfoldFresh_xy (m : Macro) (aW : ℕ) : ∀ (ts : List SegTerm), ∀ t ∈ ts.dropLast,
    (t.x,m.address t.x) ∈ unfoldFresh m aW ts ∧ (t.y,aW) ∈ unfoldFresh m aW ts
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | t :: t' :: ts, u, hu => by
      rw [List.dropLast_cons_cons] at hu
      rcases List.mem_cons.mp hu with h | hu
      · rw [h]; simp [unfoldFresh]
      · obtain ⟨h₁,h₂⟩ := mem_unfoldFresh_xy m aW (t' :: ts) u hu
        exact ⟨List.mem_append_right _ h₁,List.mem_append_right _ h₂⟩

/-- The new ribbons of the writer with their addresses: `w`, the interior and `c` at their own addresses, then the
unfolded segment. -/
def chordSegFresh (m : Macro) (n : ChordNames) (IO : List ℕ) (aW : ℕ) (ts : List SegTerm) : List (ℕ × ℕ) :=
  [(n.w,m.address n.w)] ++ IO.map (fun e => (e,m.address e)) ++
    (n.c,m.address n.c) :: unfoldFresh m aW (ts.map SegTerm.xOut)

/-- The names of the fresh chord segment entries are the inner names of the unfolded chord. -/
theorem chordSegFresh_fst (m : Macro) (n : ChordNames) (IO : List ℕ) (aW : ℕ) (ts : List SegTerm) :
    (chordSegFresh m n IO aW ts).map Prod.fst = chordUnfoldedInner n IO ts := by
  simp [chordSegFresh,chordUnfoldedInner,unfoldFresh_fst,Function.comp_def]

/-- The port list of no nodes is empty. -/
theorem portList_nil : portList [] = [] := rfl

/-- The ports of the corners of a segment: the legs, the host ribbons read (the start and every host ribbon written
but the last) and the host ribbons written. -/
theorem portList_segCorners (L : PhysicalLabels) : ∀ (start : ℕ) (ts : List SegTerm),
    (portList (segCorners L start ts)).Perm
      (ts.map SegTerm.r ++ ((start :: ts.map SegTerm.out).dropLast ++ ts.map SegTerm.out))
  | _, [] => by simp [segCorners,portList]
  | start, t :: ts => by
      have ih := portList_segCorners L t.out ts
      rw [List.perm_iff_count] at ih ⊢
      intro v
      have h := ih v
      simp only [segCorners,portList_cons,cornerNode,List.map_cons,List.map_nil,List.dropLast_cons_cons,
        List.count_append,List.count_cons,List.count_nil,List.nil_append,List.cons_append] at h ⊢
      omega

/-- The ports of the unfolded segment: its four ends, the legs read before, and the summed ribbons twice. -/
theorem portList_unfoldNodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (e₀ aW : ℕ) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm), ts ≠ [] →
      (portList (T.unfoldNodes e₀ aW h yIn b yOut ts)).Perm
        (h :: yIn :: b :: yOut :: (ts.map SegTerm.r ++ unfoldInner ts ++ unfoldInner ts))
  | _, _, _, _, [], ne => absurd rfl ne
  | h, yIn, b, yOut, [t], _ => by
      rw [List.perm_iff_count]
      intro v
      simp only [ReplayTable.unfoldNodes,unfoldInner,portList_cons,stripNode,bundleNode,cornerNode,List.map_cons,
        List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,List.count_append,List.count_cons,
        List.count_nil,List.cons_append,List.append_nil,portList_nil]
      omega
  | h, yIn, b, yOut, t :: t' :: ts, _ => by
      have ih := portList_unfoldNodes T e₀ aW t.x t.y b yOut (t' :: ts) (List.cons_ne_nil _ _)
      rw [List.perm_iff_count] at ih ⊢
      intro v
      have hv := ih v
      simp only [ReplayTable.unfoldNodes,unfoldInner,portList_append,portList_cons,stripNode,bundleNode,cornerNode,
        List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,List.count_append,
        List.count_cons,List.count_nil,List.cons_append,List.append_nil,List.append_assoc,portList_nil] at hv ⊢
      omega

/-- The summed ribbons of the unfolded segment are distinct. -/
theorem unfoldInner_xOut_nodup : ∀ ts : List SegTerm, (ts.flatMap SegTerm.names).Nodup →
    (unfoldInner (ts.map SegTerm.xOut)).Nodup
  | [], _ => List.nodup_nil
  | [t], nd => by
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,SegTerm.names,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,not_or,or_false] at nd
      simp only [List.map_cons,List.map_nil,unfoldInner,SegTerm.xOut,List.nodup_cons,List.mem_cons,List.not_mem_nil,
        or_false,List.nodup_nil,and_true,not_false_eq_true]
      exact nd.2.1.2.1
  | t :: t' :: ts, nd => by
      have nd' := List.nodup_append.mp (show (t.names ++ (t' :: ts).flatMap SegTerm.names).Nodup from nd)
      have head : [t.ℓ,t.out,t.yo,t.y].Nodup := by
        have h := nd'.1
        simp only [SegTerm.names,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,List.nodup_nil,
          not_false_eq_true,and_true] at h
        obtain ⟨-,⟨hℓx,hℓyo,hℓy,hℓo⟩,-,⟨hyoy,hyoo⟩,hyo⟩ := h
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,List.nodup_nil,and_true,
          not_false_eq_true]
        exact ⟨⟨hℓo,hℓyo,hℓy⟩,⟨Ne.symm hyoo,Ne.symm hyo⟩,hyoy⟩
      show ([t.ℓ,t.out,t.yo,t.y] ++ unfoldInner ((t' :: ts).map SegTerm.xOut)).Nodup
      refine List.nodup_append.mpr ⟨head,unfoldInner_xOut_nodup (t' :: ts) nd'.2.1,fun a ha b hb e => ?_⟩
      subst e
      refine nd'.2.2 a ?_ a (segInner_sub_names (unfoldInner_xOut_sub _ a hb)) rfl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with h | h | h | h <;> simp [SegTerm.names,h]

/-- The ports of the interior after the splice: those of the interior with `u` renamed `e₁`. -/
theorem portList_chordInterior (n : ChordNames) (Oold : List MacroVertex) :
    portList (chordInterior n Oold) = (portList Oold).map fun e => if e = n.u then n.e₁ else e := by
  simp [chordInterior,portList,renameNode,List.flatMap_map,List.map_flatMap,Function.comp_def]

/-- The last host ribbon of a non-empty segment closes the list of the host ribbons read. -/
theorem dropLast_outs_finish (start : ℕ) (ts : List SegTerm) (ne : ts ≠ []) :
    (ts.map SegTerm.out).dropLast ++ [segFinish start ts] = ts.map SegTerm.out := by
  have ne' : ts.map SegTerm.out ≠ [] := by simpa using ne
  have e : segFinish start ts = (ts.map SegTerm.out).getLast ne' := by
    unfold segFinish
    rw [List.getLast?_eq_some_getLast ne]
    simp [List.getLast_map]
  rw [e,List.dropLast_append_getLast]

/-- The boundary ribbons of the region of the chord with the corners of `Y₁`: the other legs of the two COPY nodes,
the outer `Y` ribbons `e₁`, `e₃`, the host ribbons `a`, `b`, the legs of the surviving corners and the legs of the
corners of `Y₁`. -/
def chordSegBoundary (n : ChordNames) (legsX legsY : List ℕ) (rest : List SegTerm) : List ℕ :=
  legsX.erase n.rx ++ legsY.erase n.ry ++ [n.e₁,n.e₃,n.a,n.b,n.ly₁,n.lx₂] ++ rest.map SegTerm.r

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ports of the old region** (Theorem 14.10): its summed ribbons twice, then its boundary ribbons. -/
theorem chordSeg_portsOld (n : ChordNames) (legsX legsY IO : List ℕ) (Oold : List MacroVertex) (t₁ : SegTerm)
    (rest : List SegTerm) (o₁ : t₁.out = n.d) (last : segFinish n.a' (t₁ :: rest) = n.c)
    (rxX : n.rx ∈ legsX) (ryY : n.ry ∈ legsY)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w]))) :
    (portList (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n)).Perm
      (((t₁ :: rest).map SegTerm.out ++ n.oldInner IO) ++
        (((t₁ :: rest).map SegTerm.out ++ n.oldInner IO) ++ chordSegBoundary n legsX legsY rest)) := by
  have segP := portList_segCorners T.L n.d rest
  have outs := dropLast_outs_finish n.a' (t₁ :: rest) (List.cons_ne_nil _ _)
  rw [last] at outs
  simp only [List.map_cons,o₁] at outs
  have ex := List.perm_cons_erase rxX
  have ey := List.perm_cons_erase ryY
  rw [List.perm_iff_count] at segP Oports ⊢
  intro v
  have c1 := segP v
  have c2 := Oports v
  have c3 := congrArg (List.count v) outs
  have c4 := ex.count_eq v
  have c5 := ey.count_eq v
  simp only [ChordNames.oldInner,ChordNames.colourSums,chordSegBoundary,chordOld,chordFrame,chordCorners,portList_append,
    portList_cons,ports_copyNode,stripNode,cornerNode,List.map_cons,List.map_nil,List.count_append,List.count_cons,
    List.count_nil,List.cons_append,List.nil_append,List.append_nil,List.append_assoc,o₁,
    portList_nil] at c1 c2 c3 c4 c5 ⊢
  omega

/-- **The ports of the unfolded new region** (Theorem 14.10): its summed ribbons twice, then the
same boundary ribbons. -/
theorem chordSeg_portsNew (n : ChordNames) (legsX legsY IO : List ℕ) (Oold : List MacroVertex) (e₀ aW : ℕ)
    (t₁ : SegTerm) (rest : List SegTerm) (r₁ : t₁.r = n.lx₂) (uIO : n.u ∉ IO) (uw : n.u ≠ n.w)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w]))) :
    (portList (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest))).Perm
      (chordUnfoldedInner n IO (t₁ :: rest) ++
        (chordUnfoldedInner n IO (t₁ :: rest) ++ chordSegBoundary n legsX legsY rest)) := by
  have unfP := portList_unfoldNodes T e₀ aW n.a n.w n.c n.e₃ ((t₁ :: rest).map SegTerm.xOut) (by simp)
  have inProgram : (portList (chordInterior n Oold)).Perm (IO ++ (IO ++ [n.e₁,n.w])) := by
    rw [portList_chordInterior]
    refine (Oports.map _).trans (List.Perm.of_eq ?_)
    have fixIO : IO.map (fun e => if e = n.u then n.e₁ else e) = IO := by
      conv_rhs => rw [← List.map_id IO]
      exact List.map_congr_left fun e he => ite_eq_right (fun h : e = n.u => uIO (h ▸ he))
    simp only [List.map_append,fixIO,List.map_cons,List.map_nil,↓reduceIte,ite_eq_right (Ne.symm uw)]
  have rs : ((t₁ :: rest).map SegTerm.xOut).map SegTerm.r = n.lx₂ :: rest.map SegTerm.r := by
    simp [SegTerm.xOut,r₁,Function.comp_def]
  rw [rs] at unfP
  rw [List.perm_iff_count] at unfP inProgram ⊢
  intro v
  have c1 := unfP v
  have c2 := inProgram v
  simp only [chordUnfoldedInner,chordSegBoundary,chordUnfolded,portList_append,portList_cons,ports_copyNode,
    cornerNode,List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,List.cons_append,
    List.nil_append,List.append_nil,List.append_assoc,List.singleton_append,portList_nil] at c1 c2 ⊢
  omega

/-- **The writer of tag 3 on a white bigon read as one chord** (Section 14): replace the old region of the
chord and the corners of `Y₁` by the unfolded new region. -/
def tag3WriteChordSeg (legsX legsY IO : List ℕ) (Oold : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ)
    (t₁ : SegTerm) (rest : List SegTerm) (m : Macro) : Macro :=
  m.replaceRegion (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n)
    (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest))
    ((t₁ :: rest).map SegTerm.out ++ n.oldInner IO) (chordSegFresh m n IO aW (t₁ :: rest))

/-- **The writer of tag 3 on a white bigon read as one chord takes the value to `q⁻¹` times the new value**
(Section 14). The old region is a region of the drawing whose summed ribbons have both ends in
it; the new legs and `Y` ribbons of the segment and the intermediate names `a'`, `c'`, `x` are fresh; the interior is
natural for the passage of `A_L` at every colouring of its other ports. -/
theorem tag3WriteChordSeg_value (m : Macro) (wf : m.WellFormed) (legsX legsY IO : List ℕ) (Oold : List MacroVertex)
    (n : ChordNames) (U W : Word) (e₀ aW : ℕ) (empty : m.1.word e₀ = []) (hW : m.1.word aW = W)
    (t₁ : SegTerm) (rest : List SegTerm) (s₁ : t₁.shore = false) (r₁ : t₁.r = n.lx₂) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.ribbonNames ∧ t.x ∉ m.ribbonNames ∧ t.yo ∉ m.ribbonNames ∧
      t.y ∉ m.ribbonNames)
    (freshA' : n.a' ∉ m.ribbonNames) (freshC' : n.c' ∉ m.ribbonNames)
    (ndX : legsX.Nodup) (rxX : n.rx ∈ legsX) (lxX : n.lx₂ ∈ legsX)
    (ndY : legsY.Nodup) (ryY : n.ry ∈ legsY) (lyY : n.ly₁ ∈ legsY)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup)
    (wrx : macroWord m n.rx = [(T.L.strand false,false)]) (wlx₁ : macroWord m n.lx₁ = [(T.L.strand false,false)])
    (wry : macroWord m n.ry = [(T.L.strand true,false)]) (wly₂ : macroWord m n.ly₂ = [(T.L.strand true,false)])
    (wu : macroWord m n.u = U) (we₁ : macroWord m n.e₁ = U) (ww : macroWord m n.w = W)
    (we₃ : macroWord m n.e₃ = W)
    (wh₁ : macroWord m n.h₁ = [(T.L.host,false)]) (wh₂ : macroWord m n.h₂ = [(T.L.host,false)])
    (wa : macroWord m n.a = [(T.L.host,false)]) (wb : macroWord m n.b = [(T.L.host,false)])
    (wly₁ : macroWord m n.ly₁ = [(T.L.strand true,false)])
    (wts : ∀ t ∈ t₁ :: rest, macroWord m t.r = [(T.L.strand t.shore,false)] ∧
      macroWord m t.out = [(T.L.host,false)])
    (oldU : ∀ a ∈ U, a.1 ∈ T.oldLetters) (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) (based : PathChain T.letterPath 1 W)
    (natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false) W U (fun n' w' =>
      regionValue T.alphabet m.1 (macroWord m) IO Oold (Function.update (Function.update c n.u n') n.w w'))) :
    macroDenote T.alphabet m =
      (T.q : K)⁻¹ * macroDenote T.alphabet (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m) := by
  set ts := t₁ :: rest with hts
  set R := segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n with hR
  set I := ts.map SegTerm.out ++ n.oldInner IO with hI
  set N := chordUnfoldedInner n IO ts with hN
  set fresh := chordSegFresh m n IO aW ts with hfresh
  have fn : fresh.map Prod.fst = N := chordSegFresh_fst m n IO aW ts
  set m' := T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m with hm'
  -- the names of the segment and their places
  have segNames := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp segNd).2).2).2).2).2
  have outsNd : (ts.map SegTerm.out).Nodup := segNames.sublist (outs_sublist ts)
  have cMem : n.c ∈ ts.map SegTerm.out := last ▸ segFinish_mem n.a' ts (List.cons_ne_nil _ _)
  have memI_out : ∀ e ∈ ts.map SegTerm.out, e ∈ I := fun e he => List.mem_append_left _ he
  have memI_old : ∀ e ∈ n.oldInner IO, e ∈ I := fun e he => List.mem_append_right _ he
  have wIn : n.w ∈ n.oldInner IO := by simp [ChordNames.oldInner,ChordNames.colourSums]
  have IOIn : ∀ e ∈ IO, e ∈ n.oldInner IO := fun e he => by simp [ChordNames.oldInner,he]
  -- the port identity of the old region
  have PO : (portList R).Perm (I ++ (I ++ chordSegBoundary n legsX legsY rest)) :=
    T.chordSeg_portsOld n legsX legsY IO Oold t₁ rest o₁ last rxX ryY Oports
  set Bd := chordSegBoundary n legsX legsY rest with hBd
  have portName : ∀ e ∈ portList R, e ∈ m.ribbonNames := by
    intro e he
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (sub.subset hv) p hp'
  have le2 := count_le_two wf sub
  have cnt := List.perm_iff_count.mp PO
  have cnt' : ∀ e, (portList R).count e = I.count e + (I.count e + Bd.count e) := fun e => by
    rw [cnt e,List.count_append (l₁ := I) (l₂ := I ++ Bd),List.count_append (l₁ := I) (l₂ := Bd)]
  have ndI : I.Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun e => ?_
    have := le2 e
    rw [cnt' e] at this
    omega
  have IBd : ∀ e ∈ I, e ∉ Bd := by
    intro e he hb
    have := le2 e
    rw [cnt' e] at this
    have h1 := List.count_pos_iff.mpr he
    have h2 := List.count_pos_iff.mpr hb
    omega
  have two : ∀ e ∈ I, (portList R).count e = 2 := by
    intro e he
    rw [cnt' e,List.count_eq_one_of_mem ndI he,List.count_eq_zero_of_not_mem (IBd e he)]
  have inI : ∀ e ∈ I, e ∈ m.ribbonNames := fun e he =>
    portName e (PO.symm.subset (List.mem_append_left _ he))
  have bdName : ∀ e ∈ Bd, e ∈ m.ribbonNames := fun e he =>
    portName e (PO.symm.subset (List.mem_append_right _ (List.mem_append_right _ he)))
  have inBd : ∀ e ∈ n.e₁ :: n.e₃ :: n.lx₂ :: n.ly₁ :: n.a :: n.b :: rest.map SegTerm.r, e ∈ Bd := by
    intro e he
    simp only [hBd,chordSegBoundary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he ⊢
    rcases he with h | h | h | h | h | h | h <;> simp [h]
  -- the distinct names of the old region, read off its ports
  have ndOld : (n.oldInner IO).Nodup := (List.nodup_append.mp ndI).2.1
  have ndOldJ := (List.nodup_append.mp (List.nodup_append.mp ndOld).1).1
  have uw : n.u ≠ n.w := by
    simp only [ChordNames.colourSums,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,
      List.nodup_nil,and_true] at ndOldJ
    exact Ne.symm ndOldJ.1.2.2.1
  have uIO : n.u ∉ IO := fun h =>
    (List.nodup_append.mp (List.nodup_append.mp ndOld).1).2.2 n.u (by simp [ChordNames.colourSums]) n.u h rfl
  have oldAway : ∀ e ∈ portList Oold, e ∈ n.oldInner IO → e = n.u ∨ e = n.w ∨ e ∈ IO := by
    intro e he _
    rcases List.mem_append.mp (Oports.subset he) with h | h
    · exact Or.inr (Or.inr h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inr h)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  have PN : (portList (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW ts)).Perm
      (N ++ (N ++ chordSegBoundary n legsX legsY rest)) :=
    T.chordSeg_portsNew n legsX legsY IO Oold e₀ aW t₁ rest r₁ uIO uw Oports
  -- the new names are not ribbons of the drawing
  have notA' : ∀ e ∈ m.ribbonNames, e ≠ n.a' := fun e he h => freshA' (h ▸ he)
  have notC' : ∀ e ∈ m.ribbonNames, e ≠ n.c' := fun e he h => freshC' (h ▸ he)
  have a'c' : n.a' ≠ n.c' := by
    have h := (List.nodup_cons.mp segNd).1
    simp only [List.mem_cons,not_or] at h
    exact fun e => h.2.2.2.1 e.symm
  have oldNames : ∀ e ∈ n.oldInner IO, e ∈ m.ribbonNames := fun e he => inI e (memI_old e he)
  have wIOsub : ([n.w] ++ IO).Sublist (n.oldInner IO) := by
    show (n.w :: IO).Sublist (n.w :: (([n.lx₁,n.ly₂,n.u,n.rx,n.ry] ++ IO) ++ [n.h₁,n.h₂]))
    exact List.Sublist.cons_cons n.w ((List.sublist_append_right [n.lx₁,n.ly₂,n.u,n.rx,n.ry] IO).trans
      (List.sublist_append_left _ [n.h₁,n.h₂]))
  have newSplit : ∀ e, e ∈ n.newInner IO → e ∈ [n.w] ++ IO ∨ e = n.a' ∨ e = n.c' := by
    intro e he
    simp only [ChordNames.newInner,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he ⊢
    tauto
  have notNew : ∀ e ∈ m.ribbonNames, e ∉ n.oldInner IO → e ∉ n.newInner IO := by
    intro e he hO hN'
    rcases newSplit e hN' with h | h | h
    · exact hO (wIOsub.subset h)
    · exact notA' e he h
    · exact notC' e he h
  have ndNew : (n.newInner IO).Nodup := by
    have nd₁ : ([n.w] ++ IO).Nodup := ndOld.sublist wIOsub
    simp only [ChordNames.newInner]
    refine List.nodup_append.mpr ⟨nd₁,by simp [a'c'],fun x hx y hy e => ?_⟩
    subst e
    have xn := oldNames x (wIOsub.subset hx)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact notA' _ xn rfl
    · exact notC' _ xn rfl
  have bd_out : ∀ e ∈ Bd, e ∉ n.oldInner IO ∧ e ∉ n.newInner IO := fun e he =>
    ⟨fun h => IBd e (memI_old e h) he,notNew e (bdName e he) fun h => IBd e (memI_old e h) he⟩
  have outsOut : ∀ e ∈ ts.map SegTerm.out, e ∉ n.oldInner IO ∧ e ∉ n.newInner IO := by
    intro e he
    have hO : e ∉ n.oldInner IO := fun h => (List.nodup_append.mp ndI).2.2 e he e h rfl
    exact ⟨hO,notNew e (inI e (memI_out e he)) hO⟩
  have bnd : ∀ e ∈ [n.e₁,n.e₃,n.lx₂,n.ly₁,n.a,n.b,n.c,n.d], e ∉ n.oldInner IO ∧ e ∉ n.newInner IO := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bd_out _ (inBd _ (by simp))
    · exact bd_out _ (inBd _ (by simp))
    · exact bd_out _ (inBd _ (by simp))
    · exact bd_out _ (inBd _ (by simp))
    · exact bd_out _ (inBd _ (by simp))
    · exact bd_out _ (inBd _ (by simp))
    · exact outsOut _ cMem
    · exact outsOut _ (by rw [← o₁]; exact List.mem_map_of_mem List.mem_cons_self)
  have xApart : ∀ e ∈ legsX, e ≠ n.rx → e ∉ n.oldInner IO ∧ e ∉ n.newInner IO := fun e he ne =>
    bd_out e (by simp only [hBd,chordSegBoundary,List.mem_append]; exact Or.inl (Or.inl (Or.inl
      ((List.mem_erase_of_ne ne).mpr he))))
  have yApart : ∀ e ∈ legsY, e ≠ n.ry → e ∉ n.oldInner IO ∧ e ∉ n.newInner IO := fun e he ne =>
    bd_out e (by simp only [hBd,chordSegBoundary,List.mem_append]; exact Or.inl (Or.inl (Or.inr
      ((List.mem_erase_of_ne ne).mpr he))))
  have freshOut : ∀ e, e ∉ m.ribbonNames → e ≠ n.a' → e ≠ n.c' → e ∉ n.oldInner IO ∧ e ∉ n.newInner IO :=
    fun e he ha hc => ⟨fun h => he (oldNames e h),fun h => by
      rcases newSplit e h with h | h | h
      · exact he (oldNames e (wIOsub.subset h))
      · exact ha h
      · exact hc h⟩
  have segA'C' : ∀ e ∈ ts.flatMap SegTerm.names, e ≠ n.a' ∧ e ≠ n.c' := by
    intro e he
    have h₁ := (List.nodup_cons.mp segNd).1
    have h₂ := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp segNd).2).2).2).2).1
    exact ⟨fun h => h₂ (h ▸ he),fun h => h₁ (by simp [h ▸ he])⟩
  have segChord : ∀ e ∈ ts.flatMap SegTerm.names, e ∉ n.oldInner IO ∧ e ∉ n.newInner IO := by
    intro e he
    obtain ⟨t,ht,het⟩ := List.mem_flatMap.mp he
    obtain ⟨ha,hc⟩ := segA'C' e he
    simp only [SegTerm.names,List.mem_cons,List.not_mem_nil,or_false] at het
    rcases het with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases List.mem_cons.mp ht with h | h
      · rw [h,r₁]; exact bd_out _ (inBd _ (by simp))
      · exact bd_out _ (inBd _ (by simp [List.mem_map_of_mem h]))
    · exact freshOut _ (freshSeg t ht).1 ha hc
    · exact freshOut _ (freshSeg t ht).2.1 ha hc
    · exact freshOut _ (freshSeg t ht).2.2.1 ha hc
    · exact freshOut _ (freshSeg t ht).2.2.2 ha hc
    · exact outsOut _ (List.mem_map_of_mem ht)
  have rxOld : n.rx ∈ n.oldInner IO := by simp [ChordNames.oldInner,ChordNames.colourSums]
  have ryOld : n.ry ∈ n.oldInner IO := by simp [ChordNames.oldInner,ChordNames.colourSums]
  have outsOld : ∀ e ∈ ts.map SegTerm.out, e ∉ n.oldInner IO := fun e he => (outsOut e he).1
  have legsXIn : ∀ e ∈ legsX, e = n.rx ∨ e ∈ Bd := fun e he => by
    by_cases h : e = n.rx
    · exact Or.inl h
    · exact Or.inr (by
        simp only [hBd,chordSegBoundary,List.mem_append]
        exact Or.inl (Or.inl (Or.inl ((List.mem_erase_of_ne h).mpr he))))
  have legsYIn : ∀ e ∈ legsY, e = n.ry ∨ e ∈ Bd := fun e he => by
    by_cases h : e = n.ry
    · exact Or.inl h
    · exact Or.inr (by
        simp only [hBd,chordSegBoundary,List.mem_append]
        exact Or.inl (Or.inl (Or.inr ((List.mem_erase_of_ne h).mpr he))))
  have segOut : ∀ e ∈ legsX ++ legsY ++ portList Oold ++ [n.ly₁,n.b,n.e₁], e ∉ n.a' :: n.c' :: segInner ts := by
    intro e he
    have key : e ∈ m.ribbonNames ∧ e ∉ ts.map SegTerm.out := by
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with ((h | h) | h) | h | h | h
      · rcases legsXIn e h with rfl | hb
        · exact ⟨oldNames _ rxOld,fun ho => outsOld _ ho rxOld⟩
        · exact ⟨bdName e hb,fun ho => IBd e (memI_out e ho) hb⟩
      · rcases legsYIn e h with rfl | hb
        · exact ⟨oldNames _ ryOld,fun ho => outsOld _ ho ryOld⟩
        · exact ⟨bdName e hb,fun ho => IBd e (memI_out e ho) hb⟩
      · have hO : e ∈ n.oldInner IO := by
          rcases List.mem_append.mp (Oports.subset h) with h' | h'
          · simp [ChordNames.oldInner,h']
          · rcases List.mem_append.mp h' with h'' | h''
            · simp [ChordNames.oldInner,h'']
            · simp only [List.mem_cons,List.not_mem_nil,or_false] at h''
              rcases h'' with rfl | rfl <;> simp [ChordNames.oldInner,ChordNames.colourSums]
        exact ⟨oldNames e hO,fun ho => outsOld _ ho hO⟩
      · rw [h]; exact ⟨bdName _ (inBd _ (by simp)),fun ho => IBd _ (memI_out _ ho) (inBd _ (by simp))⟩
      · rw [h]; exact ⟨bdName _ (inBd _ (by simp)),fun ho => IBd _ (memI_out _ ho) (inBd _ (by simp))⟩
      · rw [h]; exact ⟨bdName _ (inBd _ (by simp)),fun ho => IBd _ (memI_out _ ho) (inBd _ (by simp))⟩
    obtain ⟨eName,eOut⟩ := key
    intro hS
    rcases List.mem_cons.mp hS with h | hS
    · exact notA' e eName h
    rcases List.mem_cons.mp hS with h | hS
    · exact notC' e eName h
    obtain ⟨t,ht,het⟩ := List.mem_flatMap.mp hS
    simp only [List.mem_cons,List.not_mem_nil,or_false] at het
    rcases het with rfl | rfl | rfl | rfl | rfl
    · exact (freshSeg t ht).1 eName
    · exact (freshSeg t ht).2.1 eName
    · exact (freshSeg t ht).2.2.1 eName
    · exact (freshSeg t ht).2.2.2 eName
    · exact eOut (List.mem_map_of_mem ht)
  -- the new summed ribbons are distinct
  have ndN : N.Nodup := by
    have ndWIO : ([n.w] ++ IO).Nodup := ndNew.sublist (by
      simp only [ChordNames.newInner,List.append_assoc]
      exact List.sublist_append_left _ _)
    have cOut : n.c ∉ [n.w] ++ IO := fun h => (bnd n.c (by simp)).2 (by
      simp only [ChordNames.newInner,List.mem_append] at h ⊢
      exact Or.inl h)
    have unfNd := unfoldInner_xOut_nodup ts segNames
    have unfApart : ∀ e ∈ unfoldInner (ts.map SegTerm.xOut), e ∉ [n.w] ++ IO ∧ e ≠ n.c := by
      intro e he
      have eN := segInner_sub_names (unfoldInner_xOut_sub ts e he)
      refine ⟨fun h => (segChord e eN).2 (by
        simp only [ChordNames.newInner,List.mem_append] at h ⊢
        exact Or.inl h),fun h => ?_⟩
      obtain ⟨uc,huc,euc⟩ := List.mem_map.mp cMem
      rcases unfoldInner_fields _ e he with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        simp only [SegTerm.xOut] at hu'
        rcases hu' with h' | h'
        · exact names_out_apart ts segNames t ht uc huc e (by simp [h']) (h.trans euc.symm)
        · exact names_out_apart ts segNames t ht uc huc e (by simp [h']) (h.trans euc.symm)
      · rw [← List.map_dropLast] at hu
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        simp only [SegTerm.xOut] at hu'
        rcases hu' with h' | h'
        · exact out_ne_finish n.a' ts outsNd t ht (h'.symm.trans (h.trans last.symm))
        · exact names_out_apart ts segNames t (List.mem_of_mem_dropLast ht) uc huc e (by simp [h'])
            (h.trans euc.symm)
    rw [hN]
    unfold chordUnfoldedInner
    refine List.nodup_append.mpr ⟨ndWIO,List.nodup_cons.mpr ⟨fun h => (unfApart n.c h).2 rfl,unfNd⟩,
      fun a ha b hb e => ?_⟩
    subst e
    rcases List.mem_cons.mp hb with hb | hb
    · exact cOut (hb ▸ ha)
    · exact (unfApart a hb).1 ha
  -- the new names that are ribbons of the drawing are summed in the old region
  have newOut : ∀ e ∈ N, e ∈ m.ribbonNames → e ∈ I := by
    intro e he hname
    rw [hN] at he
    unfold chordUnfoldedInner at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rw [List.mem_singleton.mp he]; exact memI_old _ wIn
      · exact memI_old _ (IOIn e he)
    · rcases List.mem_cons.mp he with he | he
      · rw [he]; exact memI_out _ cMem
      · rcases unfoldInner_fields _ e he with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · exact absurd (h' ▸ hname) (freshSeg t ht).1
          · exact absurd (h' ▸ hname) (freshSeg t ht).2.2.1
        · rw [← List.map_dropLast] at hu
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · rw [h']; exact memI_out _ (List.mem_map_of_mem (List.mem_of_mem_dropLast ht))
          · exact absurd (h' ▸ hname) (freshSeg t (List.mem_of_mem_dropLast ht)).2.2.2
  have notKept : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I := by
    rw [fn]; exact newOut
  have ndF : (fresh.map Prod.fst).Nodup := by rw [fn]; exact ndN
  -- the words of the new drawing
  have kept : ∀ e, e ∉ I → e ∉ N → macroWord m' e = macroWord m e := fun e h1 h2 =>
    macroWord_replaceRegion m _ _ _ fresh e h1 (by rw [fn]; exact h2)
  have fresh_word : ∀ e a, (e,a) ∈ fresh → macroWord m' e = m.1.word a := fun e a mem =>
    macroWord_replaceRegion_fresh m _ _ _ fresh ndF e a mem
      (notKept e (List.mem_map.mpr ⟨(e,a),mem,rfl⟩))
  have ownAddr : ∀ e, (e,m.address e) ∈ fresh → macroWord m' e = macroWord m e := fun e mem => by
    rw [fresh_word e _ mem,← macroWord_eq_address]
  have freshUnf : ∀ e a, (e,a) ∈ unfoldFresh m aW (ts.map SegTerm.xOut) → (e,a) ∈ fresh := fun e a h =>
    List.mem_append_right _ (List.mem_cons_of_mem _ h)
  -- the reused names enter again at their own addresses
  have reusedAddr : ∀ e ∈ N, e ∈ m.ribbonNames → (e,m.address e) ∈ fresh := by
    intro e he hname
    rw [hN] at he
    unfold chordUnfoldedInner at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rw [List.mem_singleton.mp he]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun e => (e,m.address e)) he))
    · rcases List.mem_cons.mp he with he | he
      · rw [he]; exact List.mem_append_right _ List.mem_cons_self
      · rcases unfoldInner_fields _ e he with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · exact absurd (h' ▸ hname) (freshSeg t ht).1
          · exact absurd (h' ▸ hname) (freshSeg t ht).2.2.1
        · have hu₀ := hu
          rw [← List.map_dropLast] at hu
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · have := (mem_unfoldFresh_xy m aW (ts.map SegTerm.xOut) (SegTerm.xOut t) hu₀).1
            simp only [SegTerm.xOut] at this
            rw [h']
            exact freshUnf _ _ this
          · exact absurd (h' ▸ hname) (freshSeg t (List.mem_of_mem_dropLast ht)).2.2.2
  -- one word function for the old, the intermediate and the new names
  set Xs := (ts.dropLast).map SegTerm.x with hXs
  set wd : ℕ → Word := fun e => if e ∈ N then macroWord m' e
    else if e = n.a' ∨ e = n.c' ∨ e ∈ Xs then [(T.L.host,false)] else macroWord m e with hwd
  have newAll : ∀ e ∈ N, wd e = macroWord m' e := fun e he => by
    rw [hwd]; exact ite_eq_left he
  have notMid : ∀ e ∈ m.ribbonNames, ¬(e = n.a' ∨ e = n.c' ∨ e ∈ Xs) := by
    intro e he h
    rcases h with h | h | h
    · exact freshA' (h ▸ he)
    · exact freshC' (h ▸ he)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact (freshSeg t (List.mem_of_mem_dropLast ht)).2.1 he
  have oldAll : ∀ e ∈ m.ribbonNames, wd e = macroWord m e := by
    intro e he
    by_cases hn : e ∈ N
    · rw [newAll e hn]; exact ownAddr e (reusedAddr e hn he)
    · rw [hwd]; simp only
      rw [ite_eq_right hn,ite_eq_right (notMid e he)]
  have midHost : ∀ e, e ∉ N → (e = n.a' ∨ e = n.c' ∨ e ∈ Xs) → wd e = [(T.L.host,false)] := by
    intro e hn hm
    rw [hwd]; simp only
    rw [ite_eq_right hn,ite_eq_left hm]
  -- the intermediate names are not summed in the new region
  have segNames' := segNames
  have head := List.nodup_cons.mp segNd
  simp only [List.mem_cons,not_or] at head
  obtain ⟨⟨-,-,-,c'a',c'n⟩,hd₂⟩ := head
  have hd₅ := List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hd₂).2).2
  simp only [List.mem_cons,not_or] at hd₅
  obtain ⟨⟨-,wn⟩,hd₆⟩ := hd₅
  have a'n := (List.nodup_cons.mp hd₆).1
  have newNdAll := ndNew
  simp only [ChordNames.newInner,List.nodup_append,List.mem_append,List.mem_cons,List.mem_singleton,
    List.not_mem_nil,or_false] at newNdAll
  have midNotN : ∀ e, (e = n.a' ∨ e = n.c') → e ∉ N := by
    intro e he hN'
    rw [hN] at hN'
    unfold chordUnfoldedInner at hN'
    rcases List.mem_append.mp hN' with h | h
    · rcases he with rfl | rfl
      · exact (List.nodup_append.mp ndNew).2.2 n.a' h n.a' (by simp [ChordNames.newInner]) rfl
      · exact (List.nodup_append.mp ndNew).2.2 n.c' h n.c' (by simp [ChordNames.newInner]) rfl
    · rcases List.mem_cons.mp h with h | h
      · rcases he with rfl | rfl
        · exact a'n (h ▸ (segInner_sub_names (out_mem_segInner cMem)))
        · exact c'n (h ▸ (segInner_sub_names (out_mem_segInner cMem)))
      · have := segInner_sub_names (unfoldInner_xOut_sub ts e h)
        rcases he with rfl | rfl
        · exact a'n this
        · exact c'n this
  have xNotN : ∀ t ∈ ts.dropLast, t.x ∉ N := by
    intro t ht hN'
    have tts := List.mem_of_mem_dropLast ht
    have xNames : t.x ∈ ts.flatMap SegTerm.names := List.mem_flatMap.mpr ⟨t,tts,by simp [SegTerm.names]⟩
    obtain ⟨uc,huc,euc⟩ := List.mem_map.mp cMem
    rw [hN] at hN'
    unfold chordUnfoldedInner at hN'
    rcases List.mem_append.mp hN' with h | h
    · rcases List.mem_append.mp h with h | h
      · exact wn (List.mem_singleton.mp h ▸ xNames)
      · exact (segChord t.x xNames).2 (by simp [ChordNames.newInner,h])
    · rcases List.mem_cons.mp h with h | h
      · exact names_out_apart ts segNames t tts uc huc t.x (by simp) (h.trans euc.symm)
      · rcases unfoldInner_fields _ t.x h with ⟨u,hu,hu'⟩ | ⟨u,hu,hu'⟩
        · obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          exact names_apart (fun t => [t.x]) (fun t => [t.ℓ,t.yo]) (fun t e he => by
              simp only [List.mem_singleton] at he; simp [SegTerm.names,he])
            (fun t e he => by
              simp only [List.mem_cons,List.not_mem_nil,or_false] at he
              rcases he with he | he <;> simp [SegTerm.names,he])
            (fun t nd e he he' => by
              simp only [List.mem_singleton] at he
              subst he
              simp only [SegTerm.names,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false] at nd
              simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
              rcases he' with h' | h'
              · exact nd.2.1.1 h'.symm
              · exact nd.2.2.1.1 h')
            ts segNames t tts u₀ hu₀ t.x (List.mem_singleton_self _) (by
              rcases hu' with h' | h' <;> simp [h'])
        · rw [← List.map_dropLast] at hu
          obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hu
          simp only [SegTerm.xOut] at hu'
          rcases hu' with h' | h'
          · exact names_out_apart ts segNames t tts u₀ (List.mem_of_mem_dropLast hu₀) t.x (by simp) h'
          · exact names_apart (fun t => [t.x]) (fun t => [t.y]) (fun t e he => by
                simp only [List.mem_singleton] at he; simp [SegTerm.names,he])
              (fun t e he => by simp only [List.mem_singleton] at he; simp [SegTerm.names,he])
              (fun t nd e he he' => by
                simp only [List.mem_singleton] at he he'
                subst he
                simp only [SegTerm.names,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false] at nd
                exact nd.2.2.1.2.1 he')
              ts segNames t tts u₀ (List.mem_of_mem_dropLast hu₀) t.x (List.mem_singleton_self _)
              (by simp [h'])
  -- the two sides read with the one word function
  have oldSide : ∀ e, e ∈ I ∨ e ∈ portList R → macroWord m e = wd e := by
    intro e he
    rcases he with he | he
    · exact (oldAll e (inI e he)).symm
    · exact (oldAll e (portName e he)).symm
  have newSide : ∀ e, e ∈ N ∨ e ∈ portList (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW ts) →
      macroWord m' e = wd e := by
    intro e he
    by_cases hn : e ∈ N
    · exact (newAll e hn).symm
    · rcases he with he | he
      · exact absurd he hn
      · have hb : e ∈ Bd := by
          rcases List.mem_append.mp (PN.subset he) with h | h
          · exact absurd h hn
          · rcases List.mem_append.mp h with h | h
            · exact absurd h hn
            · exact h
        have hname := bdName e hb
        have hI' : e ∉ I := fun h => IBd e h hb
        rw [kept e hI' hn,oldAll e hname]
  -- the value
  refine macroDenote_replaceRegion T.alphabet m R _ I fresh (T.q : K)⁻¹ sub wf.names inI ndI notKept ndF
    (fun v hv p hp => ?_) (fun v hv recipe hr => ?_) fun c valid => ?_
  · have vm : v ∈ m.2.2 := (eraseAll_append_perm m.2.2 _ sub).subset (List.mem_append_left _ hv)
    exact ⟨wf.ports v vm p hp,fun hI => eraseAll_away m wf _ sub p.1 (two p.1 hI) v hv (List.mem_map_of_mem hp)⟩
  · exact wf.recipes v ((eraseAll_append_perm m.2.2 _ sub).subset (List.mem_append_left _ hv)) recipe hr
  · rw [fn]
    show regionValue T.alphabet m.1 (macroWord m) I R c = (T.q : K)⁻¹ *
      regionValue T.alphabet m.1 (macroWord m') N (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW ts) c
    rw [regionValue_congr_word T.alphabet m.1 wd (macroWord m) I R oldSide c,
      regionValue_congr_word T.alphabet m.1 wd (macroWord m') N _ newSide c]
    have bdValid : ∀ e ∈ Bd, Valid T.alphabet.dim (wd e) (c e) := fun e he => by
      rw [oldAll e (bdName e he)]
      exact valid e (List.mem_filter.mpr ⟨bdName e he,decide_eq_true fun h => IBd e h he⟩)
    have wdOld : ∀ e ∈ m.ribbonNames, ∀ w', macroWord m e = w' → wd e = w' := fun e he w' h => by
      rw [oldAll e he,h]
    have nameOld : ∀ e ∈ n.oldInner IO, e ∈ m.ribbonNames := fun e he => inI e (memI_old e he)
    have wtsWd : ∀ t ∈ ts, wd t.r = [(T.L.strand t.shore,false)] ∧ wd t.ℓ = [(T.L.strand t.shore,false)] ∧
        wd t.out = [(T.L.host,false)] ∧ wd t.yo = W := by
      intro t ht
      have ℓyo := mem_unfoldFresh_ℓyo m aW (ts.map SegTerm.xOut) (SegTerm.xOut t) (List.mem_map_of_mem ht)
      simp only [SegTerm.xOut] at ℓyo
      have inN := (mem_unfoldInner (ts.map SegTerm.xOut)).1 (SegTerm.xOut t) (List.mem_map_of_mem ht)
      simp only [SegTerm.xOut] at inN
      have NN : ∀ e ∈ unfoldInner (ts.map SegTerm.xOut), e ∈ N := fun e he => by
        rw [hN]; unfold chordUnfoldedInner; exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      have rName : t.r ∈ m.ribbonNames := by
        rcases List.mem_cons.mp ht with h | h
        · rw [h,r₁]; exact bdName _ (inBd _ (by simp))
        · exact bdName _ (inBd _ (by simp [List.mem_map_of_mem h]))
      refine ⟨wdOld _ rName _ (wts t ht).1,?_,wdOld _ (inI _ (memI_out _ (List.mem_map_of_mem ht))) _
        (wts t ht).2,?_⟩
      · rw [newAll _ (NN _ inN.1),fresh_word _ _ (freshUnf _ _ ℓyo.1),← macroWord_eq_address]
        exact (wts t ht).1
      · rw [newAll _ (NN _ inN.2),fresh_word _ _ (freshUnf _ _ ℓyo.2),hW]
    have wtsXYWd : ∀ t ∈ ts.dropLast, wd t.x = [(T.L.host,false)] ∧ wd t.y = W := by
      intro t ht
      have ht' : SegTerm.xOut t ∈ (ts.map SegTerm.xOut).dropLast := by
        rw [← List.map_dropLast]; exact List.mem_map_of_mem ht
      have xy := mem_unfoldFresh_xy m aW (ts.map SegTerm.xOut) (SegTerm.xOut t) ht'
      have inN := (mem_unfoldInner (ts.map SegTerm.xOut)).2 (SegTerm.xOut t) ht'
      simp only [SegTerm.xOut] at xy inN
      refine ⟨midHost _ (xNotN t ht) (Or.inr (Or.inr (List.mem_map_of_mem ht))),?_⟩
      have yN : t.y ∈ N := by
        rw [hN]; unfold chordUnfoldedInner; exact List.mem_append_right _ (List.mem_cons_of_mem _ inN.2)
      rw [newAll _ yN,fresh_word _ _ (freshUnf _ _ xy.2),hW]
    have naturalWd : ∀ c' : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false) W U (fun n' w' =>
        regionValue T.alphabet m.1 wd IO Oold (Function.update (Function.update c' n.u n') n.w w')) := by
      intro c'
      have e : (fun n' w' => regionValue T.alphabet m.1 wd IO Oold
          (Function.update (Function.update c' n.u n') n.w w')) = (fun n' w' => regionValue T.alphabet m.1
            (macroWord m) IO Oold (Function.update (Function.update c' n.u n') n.w w')) := by
        funext n' w'
        refine regionValue_congr_word T.alphabet m.1 (macroWord m) wd IO Oold (fun e he => ?_) _
        rcases he with he | he
        · exact oldAll e (nameOld e (by simp [ChordNames.oldInner,he]))
        · exact oldAll e (portName e (by
            unfold portList at he ⊢
            obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp he
            refine List.mem_flatMap.mpr ⟨v,?_,hp⟩
            simp only [hR,chordOld,List.mem_append]
            exact Or.inr (Or.inl (Or.inr hv))))
      rw [e]; exact natural c'
    exact T.chord_seg_region m.1 wd n legsX legsY IO Oold U W e₀ aW empty hW t₁ rest s₁ r₁ o₁ last ndOld ndNew bnd
      ndX rxX lxX ndY ryY lyY xApart yApart oldAway segNd segChord segOut
      (wdOld _ (nameOld _ (by simp [ChordNames.oldInner,ChordNames.colourSums])) _ wrx)
      (wdOld _ (nameOld _ (by simp [ChordNames.oldInner,ChordNames.colourSums])) _ wlx₁)
      (wdOld _ (nameOld _ (by simp [ChordNames.oldInner,ChordNames.colourSums])) _ wry)
      (wdOld _ (nameOld _ (by simp [ChordNames.oldInner,ChordNames.colourSums])) _ wly₂)
      (wdOld _ (nameOld _ (by simp [ChordNames.oldInner,ChordNames.colourSums])) _ wu)
      (wdOld _ (bdName _ (inBd _ (by simp))) _ we₁)
      (wdOld _ (nameOld _ wIn) _ ww)
      (wdOld _ (bdName _ (inBd _ (by simp))) _ we₃)
      (wdOld _ (nameOld _ (by simp [ChordNames.oldInner])) _ wh₁)
      (wdOld _ (nameOld _ (by simp [ChordNames.oldInner])) _ wh₂)
      (midHost _ (midNotN _ (Or.inl rfl)) (Or.inl rfl)) (midHost _ (midNotN _ (Or.inr rfl)) (Or.inr (Or.inl rfl)))
      (wdOld _ (bdName _ (inBd _ (by simp))) _ wa) (wdOld _ (bdName _ (inBd _ (by simp))) _ wb)
      (wdOld _ (bdName _ (inBd _ (by simp))) _ wly₁) wtsWd wtsXYWd oldU oldW based naturalWd c
      (fun e he => bdValid e (inBd e he))

end ReplayTable

end SymPlGH.Record.Direct
