module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxCups
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvFaces
public import SymPlGH.Paper.Section14RecordMoveWBClearRotate

/-!
# The runs of the shaded doubled leaf: the reading of the face `W` (Lemma 14.39(d))

Listed to end at `L d`, the face `W` across the leaf reads `A S_u B S_h ρ`: the entry of `L d` starts with the items `A`
of the stretch on its edge and then has the white corner `S_u` of the leaf, the entry of `R d` before it starts with
the items `B` of the stretch on the edge of `d` and then has the white corner `S_h` of the hub, and the entries before
these read the rest `ρ`. So the reading of `W` is `Y₀ A Ms` for the items `Y₀` after `L d`, with `Ms Y₀ = S_u B S_h ρ`
(`Record.slW_split`), and after the two rotations of the pipeline the content reads `S_u B S_h ρ A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A cycle of a permutation ending at `x`, whose only predecessor of `x` is `y`**, ends at `y, x`. -/
theorem cycle_end_two' (F : ℕ → ℕ) (rl : List ℕ)
    (hs : ∀ (i : ℕ) (hi : i < rl.length), F rl[i] = rl[(i + 1) % rl.length]'(Nat.mod_lt _ (by omega)))
    (hne : rl ≠ []) {x y : ℕ} (hlast : rl.getLastD 0 = x) (hinj : ∀ a ∈ rl, F a = x → a = y)
    (h1 : F x ≠ x) : ∃ M : List ℕ, rl = M ++ [y, x] := by
  have hn : 0 < rl.length := List.length_pos_of_ne_nil hne
  set n := rl.length with hnd
  have hl : rl[n - 1]'(by omega) = x := by
    rw [← hlast, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  have hn2 : 2 ≤ n := by
    by_contra hc
    have h1' : n = 1 := by omega
    have := hs 0 (by omega)
    have e1 : rl[(0 + 1) % rl.length]'(Nat.mod_lt _ (by omega)) = rl[0]'(by omega) := by
      congr 1; rw [← hnd, h1']
    have e0 : rl[0]'(by omega) = x := by rw [← hl]; congr 1; omega
    rw [e1, e0] at this
    exact h1 this
  have hy : rl[n - 2]'(by omega) = y := by
    refine hinj _ (List.getElem_mem _) ?_
    rw [hs (n - 2) (by omega)]
    rw [← hl]
    congr 1
    rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  refine ⟨rl.take (n - 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop (n - 2) rl]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_cons, List.length_nil]; omega
  · intro i h₁ h₂
    simp only [List.length_cons, List.length_nil] at h₂
    rw [List.getElem_drop]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa using hy
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [← hl]
      congr 1
      omega

/-- **The face `W` across a shaded doubled leaf, listed to end at `L d`**: it ends at `R d, L d` (in the final digon
too), and the passage `R` takes `R d` back to `d`. -/
structure SLWEnds (r : Record) (d : ℕ) : Prop where
  W_lt : Section14Record.faceOf r (r.graph.L d) < r.faces.length
  W_mem : r.slW d ∈ r.faces
  L_mem : r.graph.L d ∈ (r.slW d).1
  ends : ∃ M : List ℕ, (endAt r.program (r.slW d) (r.graph.L d)).1 = M ++ [r.graph.R d, r.graph.L d]
  RR : r.graph.R (r.graph.R d) = d
  RF : r.graph.R (r.graph.F d) = r.graph.L d

section Shape

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The face `W` across a shaded doubled leaf where the move applies** ends at `R d, L d`. -/
theorem slWEnds_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedLeaf d) : SLWEnds r d := by
  obtain ⟨y, hy, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hF : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  set zR := st.S.right y with hzR
  set zL := st.S.left y with hzL
  have hRd : (e zR).val = r.graph.R d := by rw [eR, hyd]
  have hLd : (e zL).val = r.graph.L d := by rw [eL, hyd]
  have hfz : SymPlGH.Decision.Even.Open.facePerm st.S zR = zL := by
    show st.S.left (st.S.right (st.S.right y)) = st.S.left y
    rw [hpair]
  have hwR : st.C.faceColour zR = false := by rw [st.C.colourAcrossEdge, hcol]; rfl
  have hwL : st.C.faceColour zL = false := by
    rw [← hfz, show SymPlGH.Decision.Even.Open.facePerm st.S zR = (st.S.left * st.S.right) zR from rfl,
      st.C.colourAtFace]; exact hwR
  have mL := white_mem_face hd hu hwL
  rw [hLd] at mL
  obtain ⟨hWm, hLm⟩ := faceOf_mem mL
  replace hWm : r.slW d ∈ r.faces := hWm
  replace hLm : r.graph.L d ∈ (r.slW d).1 := hLm
  have hWlt := faceOf_lt mL
  have hFL : r.graph.F (r.graph.L d) = (e (SymPlGH.Decision.Even.Open.facePerm st.S zL)).val := by rw [hF, hLd]
  have hFLL : SymPlGH.Decision.Even.Open.facePerm st.S zL ≠ zL := by
    intro h
    obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := leaf_darts_distinct (st := st) hy.1
    have h1 : st.S.left (st.S.right (st.S.left y)) = st.S.left y := h
    have h2 : st.S.right (st.S.left y) = y := st.S.left.injective h1
    have h3 : st.S.right (st.S.right (st.S.left y)) = st.S.right y := congrArg st.S.right h2
    rw [hpair] at h3
    exact d₄ h3
  have hFd : r.graph.F d = (e (SymPlGH.Decision.Even.Open.facePerm st.S y)).val := by rw [hF, hyd]
  refine ⟨hWlt, hWm, hLm, ?_, ?_, ?_⟩
  · set rl := (endAt r.program (r.slW d) (r.graph.L d)).1 with hrl
    have hrl' : rl = (r.slW d).1.rotate ((r.slW d).1.idxOf (r.graph.L d) + 1) := rfl
    have hidx : (r.slW d).1.idxOf (r.graph.L d) < (r.slW d).1.length := List.idxOf_lt_length_of_mem hLm
    have hs : ∀ (i : ℕ) (hi : i < rl.length), r.graph.F rl[i] =
        rl[(i + 1) % rl.length]'(Nat.mod_lt _ (by omega)) :=
      face_succ_of_denotes hd hu hI hWm ((r.slW d).1.idxOf (r.graph.L d) + 1)
    have hne : rl ≠ [] := by
      rw [hrl']; intro h; rw [List.rotate_eq_nil_iff] at h; rw [h] at hLm; cases hLm
    have hlast : rl.getLastD 0 = r.graph.L d := by
      rw [hrl', getLastD_rotate_succ_sb _ _ hidx, List.getElem_idxOf]
    refine cycle_end_two' r.graph.F rl hs hne hlast (fun a ha' hFa => ?_) ?_
    · have hac : a < r.graph.count := hI.facesNodup.2.1 _ hWm a (by rw [hrl'] at ha'; exact List.mem_rotate.mp ha')
      obtain ⟨z, rfl⟩ : ∃ z : Dt, (e z).val = a := ⟨e.symm ⟨a, hac⟩, by simp⟩
      rw [← hF, ← hLd, ← hfz] at hFa
      rw [← hRd]
      exact congrArg (fun z => (e z).val) ((SymPlGH.Decision.Even.Open.facePerm st.S).injective (hinj _ _ hFa))
    · rw [hFL, ← hLd]; exact fun h => hFLL (hinj _ _ h)
  · rw [← hRd, ← eR, hpair, hyd]
  · rw [hFd, ← eR, ← hLd]
    show (e (st.S.right (st.S.left (st.S.right y)))).val = (e (st.S.left y)).val
    rw [hy.2.2.1, hpair]

end Shape

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The face `W` read from the items after `L d`**: the reading of `W` is `Y₀ A Ms` with `Ms Y₀ = S_u B S_h ρ`. -/
theorem Record.slW_split (hI : RunInv K r) (hFS : SLWEnds r d) :
    ∃ Ms : List RItem, Record.faceReading (r.slW d) = r.slY₀ d ++ r.slA d ++ Ms ∧
      Ms ++ r.slY₀ d = r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d := by
  set f := r.slW d with hf
  have hfm : f ∈ r.faces := hFS.W_mem
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hfm
  set i := f.1.idxOf (r.graph.L d) with hi
  have hil : i < f.1.length := List.idxOf_lt_length_of_mem hFS.L_mem
  have hil' : i < f.2.1.length := by rw [hlen]; exact hil
  set g := endAt r.program f (r.graph.L d) with hg
  have hg1 : g.1 = f.1.rotate (i + 1) := rfl
  have hg2 : g.2.1 = f.2.1.rotate (i + 1) := rfl
  have hen : r.slEn d = g.2.1 := rfl
  -- the reading is `Y₀ X`, the listing reads `X Y₀`
  set X := (f.2.1.take (i + 1)).reverse.flatten with hX
  have hY₀ : r.slY₀ d = (f.2.1.drop (i + 1)).reverse.flatten := rfl
  have hread : Record.faceReading f = r.slY₀ d ++ X := by
    unfold Record.faceReading
    conv_lhs => rw [← List.take_append_drop (i + 1) f.2.1]
    rw [List.reverse_append, List.flatten_append, hY₀]
  have hrot : g.2.1.reverse.flatten = X ++ r.slY₀ d := by
    rw [hg2, List.rotate_eq_drop_append_take (by omega), List.reverse_append, List.flatten_append, hY₀]
  -- the entries of the listing
  obtain ⟨M, hends⟩ := hFS.ends
  have hzip : ∀ p ∈ g.1.zip g.2.1, p ∈ f.1.zip f.2.1 := by
    intro p hp
    rw [hg1, hg2, zip_rotate hlen.symm] at hp
    exact List.mem_rotate.mp hp
  have hgl1 : g.1.length = M.length + 2 := by rw [show g.1 = M ++ [r.graph.R d, r.graph.L d] from hends]; simp
  have hgl : g.2.1.length = M.length + 2 := by rw [hg2, List.length_rotate, hlen, ← List.length_rotate, ← hg1, hgl1]
  have hstart : ∀ k (h₁ : k < g.1.length) (h₂ : k < g.2.1.length),
      r.stretchItems (r.graph.right.getD (g.1[k]) 0) <+: g.2.1[k] := fun k h₁ h₂ =>
    hI.entriesStart f hfm (g.1[k], g.2.1[k]) (hzip _ (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩))
  have e1B : g.1[M.length]'(by omega) = r.graph.R d := by simp [show g.1 = M ++ [r.graph.R d, r.graph.L d] from hends]
  set eB := g.2.1[M.length]'(by omega) with heB
  set eA := g.2.1[M.length + 1]'(by omega) with heA
  have hB : r.slBs d <+: eB := by
    have h := hstart M.length (by omega) (by omega)
    rw [e1B, show r.graph.right.getD (r.graph.R d) 0 = r.graph.R (r.graph.R d) from rfl, hFS.RR] at h
    exact h
  have hgE : g.2.1 = g.2.1.take M.length ++ [eB, eA] := by
    apply List.ext_getElem
    · simp [hgl]
    · intro k h₁ h₂
      by_cases hk : k < M.length
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        have hk' : k = M.length ∨ k = M.length + 1 := by omega
        rcases hk' with rfl | rfl <;> simp [heB, heA, show min M.length g.2.1.length = M.length by omega]
  have hSegR : r.slSegR d = eB.drop (r.slBs d).length := by
    unfold Record.slSegR
    rw [hen, hgl, show M.length + 2 - 2 = M.length by omega, List.getD_eq_getElem _ _ (by omega)]
  have hSegU : r.slSegU d = eA.drop (r.slA d).length := by
    unfold Record.slSegU
    rw [hen, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hgl,
      show M.length + 2 - 1 = M.length + 1 by omega, List.getElem?_eq_getElem (by omega)]
    rfl
  have hRho : r.slRho d = (g.2.1.take M.length).reverse.flatten := by
    unfold Record.slRho; rw [hen, hgl]; rfl
  have hlist : g.2.1.reverse.flatten = eA ++ eB ++ r.slRho d := by
    conv_lhs => rw [hgE]
    rw [hRho]; simp
  -- the entry of `L d` starts with `A`
  have hA : r.slA d <+: f.2.1[i] := by
    have h := hI.entriesStart f hfm (f.1[i], f.2.1[i])
      (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)
    rw [List.getElem_idxOf hil] at h
    exact h
  have hXA : r.slA d <+: X := by
    refine hA.trans ?_
    rw [hX, List.take_succ_eq_append_getElem hil', List.reverse_append]
    simp
  have hEA : r.slA d <+: eA := by
    have h := hstart (M.length + 1) (by omega) (by omega)
    have e1A : g.1[M.length + 1]'(by omega) = r.graph.L d := by
      simp [show g.1 = M ++ [r.graph.R d, r.graph.L d] from hends]
    rw [e1A] at h
    exact h
  obtain ⟨Ms, hMs⟩ := hXA
  refine ⟨Ms, by rw [hread, ← hMs, List.append_assoc], ?_⟩
  have h1 : r.slA d ++ (Ms ++ r.slY₀ d) = r.slA d ++ (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d) := by
    rw [← List.append_assoc, hMs, ← hrot, hlist, hSegU, hSegR]
    obtain ⟨u, hu⟩ := hEA
    obtain ⟨v, hv⟩ := hB
    rw [← hu, ← hv]
    simp
  exact List.append_cancel_left h1

end SymPlGH.Paper.Section14Record
