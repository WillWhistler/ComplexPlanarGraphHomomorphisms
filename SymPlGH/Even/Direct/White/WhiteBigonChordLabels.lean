module

public import SymPlGH.Even.Direct.White.WhiteBigonChordRows
public import SymPlGH.Even.Direct.White.WhiteBigonChordWrite
public import SymPlGH.Even.Direct.White.WhiteBigonBarePlanar
public import SymPlGH.Even.Direct.White.WhitePetalPlanar
public import SymPlGH.Even.Direct.StemSteps
public import SymPlGH.Even.Direct.StemChain

/-!
# The labels of the two regions of the chord

See Theorem 14.10 and Lemma 14.23. Labels of the ports of the corners of a host
path, distinct and read through their names, are a chain of corners: each corner reads the mate of the label the
previous one writes (`segCorners_labels`). The labels written for the unfolded segment (`chordTermsL`: the leg of every
corner, a new leg and a new outer side, the wire, the host ribbon it writes) read, through their names, as the nodes of
the unfolded segment (`unfoldNodes_labelNames`). The labels of a chain of corners and of an unfolded chain, up to
order (`cornerRows_flatten`, `termRows_chordTermsL_flatten`). A refilled region whose regions contract to one row, or
whose new region contracts to the two blocks of that row, keeps a drawing plane
(`Macro.isPlanar_of_regionSteps_or_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner

/-- **A refilled region keeps a drawing plane** (Section 14) when every labelling of the region and the
rest extends to the new region so that the old region contracts to one row `L ++ R₂` and the new region contracts to
that row or to its two blocks `L` and `R₂`. -/
theorem Macro.isPlanar_of_regionSteps_or_split (m m' : Macro) (wf : m.WellFormed) (R R' X : List MacroVertex)
    (hn : m.2.2.Perm (R ++ X)) (hn' : m'.2.2.Perm (R' ++ X))
    (key : ∀ labR labX : List (List (ℕ × Bool)),
      labR.map (List.map Prod.fst) = R.map (fun v => v.2.map Prod.fst) →
      labX.map (List.map Prod.fst) = X.map (fun v => v.2.map Prod.fst) →
      (labR ++ labX).flatten.Nodup → LabelsMated (labR ++ labX) →
      ∃ (labR' : List (List (ℕ × Bool))) (L R₂ : List (ℕ × Bool)),
        labR'.map (List.map Prod.fst) = R'.map (fun v => v.2.map Prod.fst) ∧
        (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) ∧
        LabelSteps flipEnd' labR [L ++ R₂] ∧
        (LabelSteps flipEnd' labR' [L ++ R₂] ∨ (L ≠ [] ∧ R₂ ≠ [] ∧ LabelSteps flipEnd' labR' [L, R₂])))
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  set m₀ : Macro := (m.1, (m.2.1, R ++ X)) with hm₀
  obtain ⟨lab, -, pl₀, planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf)
    (show m₀.2.2.Perm m.2.2 from hn.symm) planar
  have names := pl₀.names
  simp only [hm₀, List.map_append] at names
  obtain ⟨labR, labX, rfl, hR, hX⟩ := List.map_eq_append_iff.mp names
  obtain ⟨labR', L, R₂, nR', nd', mate', sR, sR'⟩ := key labR labX hR hX pl₀.nodup pl₀.mate
  set m₀' : Macro := (m'.1, (m'.2.1, R' ++ X)) with hm₀'
  have pl₀' : m₀'.PortLabels (labR' ++ labX) := ⟨by simp [hm₀', List.map_append, nR', hX], nd', mate'⟩
  have rows₀ := (m₀.isPlanar_iff_rowsPlanar pl₀).mp planar₀
  have h₁ : RowsPlanar flipEnd' ((L ++ R₂) :: labX) := rows₀.steps (sR.append_rows labX)
  have h₃ : RowsPlanar flipEnd' (labR' ++ labX) := by
    rcases sR' with s | ⟨hL, hR₂, s⟩
    · exact rowsPlanar_of_labelSteps (s.append_rows labX) pl₀'.nodup pl₀'.mate h₁
    · exact rowsPlanar_of_labelSteps (s.append_rows labX) pl₀'.nodup pl₀'.mate (RowsPlanar.split h₁ hL hR₂)
  obtain ⟨-, -, -, done⟩ := Macro.isPlanar_of_perm pl₀' (show m'.2.2.Perm m₀'.2.2 from hn')
    ((m₀'.isPlanar_iff_rowsPlanar pl₀').mpr h₃)
  exact done

/-- The labels of the unfolded segment (Theorem 14.10): for every corner the label of its leg `r`, a
new leg `ℓ` and a new
outer side `yo` (each read `false` first), the wire it writes (a new ribbon `y`, the outer side `e₃` of the strip of
`y` at the last corner) and the label `o` of the host ribbon it writes. -/
def chordTermsL (e₃L : ℕ × Bool) : List SegTerm → List (ℕ × Bool) → List (ℕ × Bool) →
    List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
  | [t], r :: _, o :: _ => [(r, (t.ℓ, false), (t.yo, false), e₃L, o)]
  | t :: t' :: ts, r :: rs, o :: os =>
      (r, (t.ℓ, false), (t.yo, false), (t.y, false), o) :: chordTermsL e₃L (t' :: ts) rs os
  | _, _, _ => []

/-- The new labels of the unfolded segment: the two ends of every new leg, outer side and wire. -/
def chordFreshL (ts : List SegTerm) : List (ℕ × Bool) :=
  ts.flatMap (fun t => [(t.ℓ, false), (t.ℓ, true), (t.yo, false), (t.yo, true)]) ++
    ts.dropLast.flatMap (fun t => [(t.y, false), (t.y, true)])

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The labels written for the unfolded segment read as its nodes** (Theorem 14.10). -/
theorem unfoldNodes_labelNames (e₀ aW : ℕ) (e₃L : ℕ × Bool) : ∀ (ts : List SegTerm) (h yIn b : ℕ)
    (rs os : List (ℕ × Bool)) (x y : ℕ × Bool), x.1 = h → y.1 = yIn →
    rs.map Prod.fst = ts.map SegTerm.r → os.map Prod.fst = ts.map SegTerm.x → ts.getLast?.map SegTerm.x = some b →
    (T.unfoldNodes e₀ aW h yIn b e₃L.1 ts).map (fun v => v.2.map Prod.fst) =
      (termRows flipEnd' x y (chordTermsL e₃L ts rs os)).map (List.map Prod.fst)
  | [], _, _, _, _, _, _, _, _, _, _, _, hb => by simp at hb
  | [t], h, yIn, b, rs, os, x, y, hx, hy, hr, ho, hb => by
      obtain ⟨r, rfl⟩ : ∃ r, rs = [r] := by
        match rs, hr with
        | [r], _ => exact ⟨r, rfl⟩
        | [], h' => simp at h'
        | _ :: _ :: _, h' => simp at h'
      obtain ⟨o, rfl⟩ : ∃ o, os = [o] := by
        match os, ho with
        | [o], _ => exact ⟨o, rfl⟩
        | [], h' => simp at h'
        | _ :: _ :: _, h' => simp at h'
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hr ho
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hb
      simp [unfoldNodes, chordTermsL, termRows, stripNode, bundleNode, cornerNode, flipEnd', hx, hy, hr, ho, hb]
  | t :: t' :: ts, h, yIn, b, rs, os, x, y, hx, hy, hr, ho, hb => by
      obtain ⟨r, rs, rfl⟩ : ∃ r rs', rs = r :: rs' := by
        match rs, hr with
        | r :: rs', _ => exact ⟨r, rs', rfl⟩
        | [], h' => simp at h'
      obtain ⟨o, os, rfl⟩ : ∃ o os', os = o :: os' := by
        match os, ho with
        | o :: os', _ => exact ⟨o, os', rfl⟩
        | [], h' => simp at h'
      simp only [List.map_cons, List.cons.injEq] at hr ho
      have hb' : (t' :: ts).getLast?.map SegTerm.x = some b := by
        simpa [List.getLast?_cons_cons] using hb
      have ih := unfoldNodes_labelNames e₀ aW e₃L (t' :: ts) t.x t.y b rs os o (t.y, false) ho.1 rfl hr.2 ho.2 hb'
      simp only [unfoldNodes, chordTermsL, termRows, List.map_cons, List.map_append, List.cons_append]
      rw [← ih]
      simp [stripNode, bundleNode, cornerNode, flipEnd', hx, hy, hr.1, ho.1]

end ReplayTable

/-- The labels of a chain of corners, up to order: the legs, the ribbons written, the mates of the ribbons read. -/
theorem cornerRows_flatten {α : Type} [DecidableEq α] (p : α → α) : ∀ (o : α) (cs : List (α × α)),
    (cornerRows p o cs).flatten.Perm (cs.map Prod.fst ++ cs.map Prod.snd ++ (o :: cs.map Prod.snd).dropLast.map p)
  | _, [] => by simp [cornerRows]
  | o, (r, o') :: cs => by
      have ih := cornerRows_flatten p o' cs
      simp only [cornerRows, List.flatten_cons, List.map_cons]
      rw [List.perm_iff_count] at ih ⊢
      intro z
      have c := ih z
      cases hcs : cs.map Prod.snd with
      | nil =>
          rw [hcs] at c
          simp only [List.dropLast_cons_cons, List.map_cons, List.map_nil, List.count_append,
            List.count_cons, List.count_nil, List.cons_append, List.nil_append, List.dropLast_singleton] at c ⊢
          omega
      | cons o₂ os =>
          rw [hcs] at c
          simp only [List.dropLast_cons_cons, List.map_cons, List.count_append, List.count_cons, List.count_nil,
            List.cons_append, List.nil_append] at c ⊢
          omega

/-- Every label written by a corner of a chain lies in the rows of the chain. -/
theorem mem_cornerRows_snd {α : Type} [DecidableEq α] (p : α → α) : ∀ (o : α) (cs : List (α × α)),
    ∀ c ∈ cs, c.2 ∈ (cornerRows p o cs).flatten
  | _, [], c, hc => absurd hc List.not_mem_nil
  | o, (r, o') :: cs, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · simp [cornerRows]
      · simp only [cornerRows, List.flatten_cons, List.mem_append]
        exact Or.inr (mem_cornerRows_snd p o' cs c hc)

/-- The first entries of the labels of an unfolded chain are the leg labels. -/
theorem chordTermsL_fst (e₃L : ℕ × Bool) : ∀ (ts : List SegTerm) (rs os : List (ℕ × Bool)),
    rs.length = ts.length → os.length = ts.length → (chordTermsL e₃L ts rs os).map (·.1) = rs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | [t], [r], [o], _, _ => rfl
  | [_], [], _, h, _ => by simp at h
  | [_], _ :: _ :: _, _, h, _ => by simp at h
  | [_], [_], [], _, h => by simp at h
  | [_], [_], _ :: _ :: _, _, h => by simp at h
  | t :: t' :: ts, r :: rs, o :: os, hr, ho => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hr ho
      simp [chordTermsL, chordTermsL_fst e₃L (t' :: ts) rs os hr ho]
  | _ :: _ :: _, [], _, h, _ => by simp at h
  | _ :: _ :: _, _ :: _, [], _, h => by simp at h

/-- The wire and the host ribbon written last by an unfolded chain: the outer side `e₃` and the last host label. -/
theorem chordTermsL_getLast (e₃L : ℕ × Bool) : ∀ (ts : List SegTerm) (rs os : List (ℕ × Bool)),
    ts ≠ [] → rs.length = ts.length → os.length = ts.length →
    (chordTermsL e₃L ts rs os).getLast?.map (fun t => (t.2.2.2.1, t.2.2.2.2)) = os.getLast?.map (fun o => (e₃L, o))
  | [], _, _, ne, _, _ => absurd rfl ne
  | [_], [_], [_], _, _, _ => rfl
  | [_], [], _, _, h, _ => by simp at h
  | [_], _ :: _ :: _, _, _, h, _ => by simp at h
  | [_], [_], [], _, _, h => by simp at h
  | [_], [_], _ :: _ :: _, _, _, h => by simp at h
  | t :: t' :: ts, r :: rs, o :: os, _, hr, ho => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hr ho
      have ih := chordTermsL_getLast e₃L (t' :: ts) rs os (List.cons_ne_nil _ _) hr ho
      have osne : os ≠ [] := by intro h; rw [h] at ho; simp at ho
      obtain ⟨z, hz⟩ : ∃ z, os.getLast? = some z := ⟨os.getLast osne, List.getLast?_eq_some_getLast osne⟩
      rw [hz] at ih
      obtain ⟨w, hw, -⟩ : ∃ w, (chordTermsL e₃L (t' :: ts) rs os).getLast? = some w ∧ True := by
        cases h : (chordTermsL e₃L (t' :: ts) rs os).getLast? with
        | none => rw [h] at ih; simp at ih
        | some w => exact ⟨w, rfl, trivial⟩
      rw [hw] at ih
      simp only [chordTermsL, List.getLast?_cons, hw, hz, Option.getD_some, Option.map_some]
      simpa using ih
  | _ :: _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _ :: _, _ :: _, [], _, _, h => by simp at h

/-- **The labels of an unfolded chain, up to order** (Theorem 14.10): the legs, the host ribbons
written, the mates of the
host ribbons read, the mate of the first wire read, the last wire, and the new labels. -/
theorem termRows_chordTermsL_flatten (e₃L : ℕ × Bool) : ∀ (ts : List SegTerm) (rs os : List (ℕ × Bool))
    (x y : ℕ × Bool), ts ≠ [] → rs.length = ts.length → os.length = ts.length →
    (termRows flipEnd' x y (chordTermsL e₃L ts rs os)).flatten.Perm
      (rs ++ os ++ (x :: os).dropLast.map flipEnd' ++ [flipEnd' y, e₃L] ++ chordFreshL ts)
  | [], _, _, _, _, ne, _, _ => absurd rfl ne
  | [t], rs, os, x, y, _, hr, ho => by
      obtain ⟨r, rfl⟩ : ∃ r, rs = [r] := by
        match rs, hr with
        | [r], _ => exact ⟨r, rfl⟩
        | [], h' => simp at h'
        | _ :: _ :: _, h' => simp at h'
      obtain ⟨o, rfl⟩ : ∃ o, os = [o] := by
        match os, ho with
        | [o], _ => exact ⟨o, rfl⟩
        | [], h' => simp at h'
        | _ :: _ :: _, h' => simp at h'
      simp only [chordTermsL, termRows, chordFreshL, List.flatten_cons, List.flatten_nil, List.dropLast_cons_cons,
        List.dropLast_singleton, List.flatMap_nil, List.flatMap_cons, List.map_cons, List.map_nil, List.append_nil]
      rw [List.perm_iff_count]
      intro z
      simp only [flipEnd', Bool.not_false, List.count_append, List.count_cons, List.count_nil, List.cons_append,
        List.nil_append]
      omega
  | t :: t' :: ts, rs, os, x, y, _, hr, ho => by
      obtain ⟨r, rs, rfl⟩ : ∃ r rs', rs = r :: rs' := by
        match rs, hr with
        | r :: rs', _ => exact ⟨r, rs', rfl⟩
        | [], h' => simp at h'
      obtain ⟨o, os, rfl⟩ : ∃ o os', os = o :: os' := by
        match os, ho with
        | o :: os', _ => exact ⟨o, os', rfl⟩
        | [], h' => simp at h'
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hr ho
      have ih := termRows_chordTermsL_flatten e₃L (t' :: ts) rs os o (t.y, false) (List.cons_ne_nil _ _) hr ho
      simp only [chordTermsL, termRows, List.flatten_cons]
      rw [List.perm_iff_count] at ih ⊢
      intro z
      have c := ih z
      have dl : (x :: o :: os).dropLast = x :: (o :: os).dropLast := List.dropLast_cons_cons
      have fr : chordFreshL (t :: t' :: ts) = [(t.ℓ, false), (t.ℓ, true), (t.yo, false), (t.yo, true)] ++
          ((t' :: ts).flatMap (fun t => [(t.ℓ, false), (t.ℓ, true), (t.yo, false), (t.yo, true)])) ++
          ([(t.y, false), (t.y, true)] ++ (t' :: ts).dropLast.flatMap (fun t => [(t.y, false), (t.y, true)])) := by
        simp [chordFreshL, List.dropLast_cons_cons, List.append_assoc]
      have fr' : chordFreshL (t' :: ts) = ((t' :: ts).flatMap (fun t => [(t.ℓ, false), (t.ℓ, true), (t.yo, false),
          (t.yo, true)])) ++ (t' :: ts).dropLast.flatMap (fun t => [(t.y, false), (t.y, true)]) := rfl
      rw [fr'] at c
      rw [dl, fr]
      simp only [flipEnd', Bool.not_false, List.map_cons, List.count_append, List.count_cons, List.count_nil,
        List.cons_append, List.nil_append, List.append_assoc] at c ⊢
      omega

/-- **The labels of the corners of a host path** (Theorem 14.10): distinct labels of the ports of
the corners read through
their names are a chain of corners, each corner reading the mate of the label written before it. -/
theorem segCorners_labels (L : PhysicalLabels) : ∀ (start : ℕ) (ts : List SegTerm) (lab : List (List (ℕ × Bool)))
    (s₀ : ℕ × Bool), lab.map (List.map Prod.fst) = (segCorners L start ts).map (fun v => v.2.map Prod.fst) →
    s₀.1 = start → (s₀ :: lab.flatten).Nodup →
    ∃ cs : List ((ℕ × Bool) × (ℕ × Bool)), lab = cornerRows flipEnd' s₀ cs ∧
      cs.map (fun c => c.1.1) = ts.map SegTerm.r ∧ cs.map (fun c => c.2.1) = ts.map SegTerm.out
  | _, [], lab, _, h, _, _ => ⟨[], by simpa [segCorners, cornerRows] using h, rfl, rfl⟩
  | start, t :: ts, lab, s₀, h, hs, nd => by
      simp only [segCorners, List.map_cons, cornerNode] at h
      obtain ⟨row, lab', rfl, hrow, hlab'⟩ := List.map_eq_cons_iff.mp h
      obtain ⟨u₀, u₁, u₂, rfl, hu₀, hu₁, hu₂⟩ := three_of_map_fst (by simpa using hrow)
      have nd' : (u₂ :: lab'.flatten).Nodup := by
        refine nd.sublist ?_
        simp only [List.flatten_cons, List.cons_append, List.nil_append]
        exact (((List.Sublist.refl _).cons u₁).cons u₀).cons s₀
      obtain ⟨cs, hcs, hr, ho⟩ := segCorners_labels L t.out ts lab' u₂ hlab' hu₂ nd'
      have e₁ : u₁ = flipEnd' s₀ := eq_flipEnd'_of_name (by rw [hu₁, hs]) (fun e => by
        have := (List.nodup_cons.mp nd).1
        exact this (by rw [← e]; simp))
      refine ⟨(u₀, u₂) :: cs, ?_, by simp [hu₀, hr], by simp [hu₂, ho]⟩
      rw [hcs, e₁]
      rfl

/-- The label written last by a chain of corners has the name of the last host ribbon. -/
theorem cornerLast_name {cs : List ((ℕ × Bool) × (ℕ × Bool))} {ts : List SegTerm} {s₀ : ℕ × Bool} {start : ℕ}
    (ho : cs.map (fun c => c.2.1) = ts.map SegTerm.out) (hs : s₀.1 = start) :
    ((cs.getLast?.map Prod.snd).getD s₀).1 = segFinish start ts := by
  unfold segFinish
  have h : (cs.getLast?.map fun c => c.2.1) = ts.getLast?.map SegTerm.out := by
    rw [← List.getLast?_map, ← List.getLast?_map, ho]
  cases hc : cs.getLast? with
  | none =>
      rw [hc] at h
      cases ht : ts.getLast? with
      | none => simpa using hs
      | some t => rw [ht] at h; simp at h
  | some c =>
      rw [hc] at h
      cases ht : ts.getLast? with
      | none => rw [ht] at h; simp at h
      | some t =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq] at h
          simpa using h

/-- **The labels of a COPY node read from two consecutive legs** (Theorem 14.10 and Lemma 14.23):
rotated to the first, with the
second next, and without the first, rotated to the second and read as the legs without the first. -/
theorem copyRow_rotated {Zr : List (ℕ × Bool)} {l : List ℕ} {a c : ℕ} {rest : List ℕ} (ndZ : Zr.Nodup)
    (eZ : Zr.map Prod.fst = l) (ndl : l.Nodup) (hrot : l.IsRotated (a :: c :: rest)) :
    ∃ (z₁ z₂ : ℕ × Bool) (A : List (ℕ × Bool)), z₁.1 = a ∧ z₂.1 = c ∧ z₁ ∈ Zr ∧ z₂ ∈ Zr ∧
      Zr.IsRotated (z₁ :: z₂ :: A) ∧ (Zr.erase z₁).IsRotated (z₂ :: A) ∧ (Zr.erase z₁).map Prod.fst = l.erase a := by
  obtain ⟨n, hn⟩ := hrot
  have hm : (Zr.rotate n).map Prod.fst = a :: c :: rest := by rw [List.map_rotate, eZ, hn]
  obtain ⟨z₁, t, ht, hz₁, ht'⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨z₂, A, rfl, hz₂, -⟩ := List.map_eq_cons_iff.mp ht'
  have ndrot : (z₁ :: z₂ :: A).Nodup := ht ▸ (List.nodup_rotate.mpr ndZ)
  have m₁ : z₁ ∈ Zr := List.mem_rotate.mp (ht ▸ List.mem_cons_self)
  have m₂ : z₂ ∈ Zr := List.mem_rotate.mp (ht ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have fz : Zr.formPerm z₁ = z₂ := by
    rw [← List.formPerm_rotate Zr ndZ n, ht]
    exact List.formPerm_apply_head _ _ _ ndrot
  have ne : z₁ ≠ z₂ := fun e => by subst e; simp at ndrot
  obtain ⟨A', r₁, r₂⟩ := rot_erase_of_formPerm ndZ m₁ fz ne
  refine ⟨z₁, z₂, A', hz₁, hz₂, m₁, m₂, r₁, r₂, ?_⟩
  rw [← eZ, ← hz₁]
  refine (erase_map_of_injOn Prod.fst z₁ Zr fun z hz e => ?_).symm
  exact List.inj_on_of_nodup_map (eZ ▸ ndl) hz m₁ e

end SymPlGH.Record.Direct
