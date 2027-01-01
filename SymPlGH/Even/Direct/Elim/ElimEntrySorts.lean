module

public import SymPlGH.Even.Direct.Elim.ElimFrameTyping

/-!
# The carried entries of the elimination at the sorts of their variables

Lemma 13.27 (the stored list `L_{λ,μ}(g)` carries the sort `c` to the fixed sort `λ⁻¹μc`, so the sort of an output
variable is known without knowing `g`), Lemma 14.37 (a key is kept when its sort action sends the start sorts to the
prescribed reader sorts), Lemma 13.25, on the elimination of Lemmas 14.23, 14.34 and 14.37.

Read a state at a right lift `ρ`, its leaves at the twists of its occurrences there (`leafTwAt`) and its frames at
values `ν`. A carried entry is at the sort of its variable (`EntSortAt`) when its member carries the sort of the start
reader of the label of its letter to the sort of the typed letter of its variable at the lift of the variable. A state
has its entries at their sorts at `ρ` (`EntSortsL`) when every entry whose word is one letter is, its variable and its
member reading variables of the state.

* A rotation keeps the entries; the rotated state read at `ρ'` is the state read at the lift before the moved port
  (`entSortsL_rot`, `entSortsL_rotKW`, along `rotLiftBack`).
* A tensor product reads its first arm at the left lift of the row of the second and places the entries of the second
  arm after the variables of the first (`entSortsL_tensor`).
* At a cap whose equations `ν` solves at the leaves of the state, the substitutions are invisible, and a read entry
  carries the variable of the entry at its entering letter under the member of that entry times the member of the
  leaving run relative to that of the entering run. Both runs of the pair, read from the lift of the first port, type
  the letter of the run of the first port, so they carry the start sort to one sort and the read entry is at the sort of
  the entry it repeats (`sort_readEntry`, `entSortsL_capNode`).

So, from the nodes at the lifts of the elimination (`elimLift`), the elimination keeps the entries at their sorts when
its cap states are typed at their lifts (`entSortsL_eliminateM`), and the closure of its nodes has its entries at their
sorts at the lift one (`entSortsL_closeNodesM`, `entSortsL_frameTwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Sorts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)

/-- **A read entry is at the sort of the entry it repeats** Lemma 13.27: when the members `av`, `bv` of the two runs
of the pair carry the start sort `S` to one sort and the member `tv` of the entry carries it to the sort of the
variable, so does `tv · av⁻¹ · bv`. -/
theorem sort_readEntry
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (S : H × Fin R₀.letters) (av bv tv l₀ l : H) (x a : Fin R₀.letters)
    (ha : RT.letterSort (T.lo (S.1 * av⁻¹) S.2) = RT.letterSort (T.lo l₀ x))
    (hb : RT.letterSort (T.lo (S.1 * bv⁻¹) S.2) = RT.letterSort (T.lo l₀ x))
    (ht : RT.letterSort (T.lo (S.1 * tv⁻¹) S.2) = RT.letterSort (T.lo l a)) :
    RT.letterSort (T.lo (S.1 * (tv * av⁻¹ * bv)⁻¹) S.2) = RT.letterSort (T.lo l a) := by
  have hab := hsortR _ _ _ _ (av * tv⁻¹) (hb.trans ha.symm)
  rw [show S.1 * av⁻¹ * (av * tv⁻¹) = S.1 * tv⁻¹ by group] at hab
  rw [show S.1 * (tv * av⁻¹ * bv)⁻¹ = S.1 * bv⁻¹ * (av * tv⁻¹) by group, hab, ht]

end Sorts

section Fits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- **A carried entry of an expression read at the right lift `ρ` is at the sort of its variable**
(Lemmas 13.27 and 14.37): when the word of its letter is that letter alone and its variable reads
the letter `a` at the lift `l`, its
member, read at the leaves at the twists of the occurrences at `ρ` and the frames at `ν`, carries the sort of the start
reader of the label of the letter to the sort of the typed letter of `a` at `l`. -/
def EntSortAt (ν : ℕ → H) (c : CExpr R₀.signature) (ρ : H) (e : AccTerm × (ℕ × ℕ × Bool) × ℕ) : Prop :=
  ∀ (a : Fin R₀.letters) (l : H), (varLifts T X ws c ρ)[e.2.2]? = some (some a, l) →
    ∀ t' : DecoLetter, decoWordAt P e.2.1.1 e.2.1.2.2 = [t'] →
      RT.letterSort (T.lo ((st t'.2.1).1 * (e.1.eval (leafTwAt T X ws c ρ) ν)⁻¹) (st t'.2.1).2) =
        RT.letterSort (T.lo l a)

/-- **The carried entries of a state read at the right lift `ρ` are at the sorts of their
variables** (Lemmas 13.27 and 14.37): every entry has a variable of the state and a member reading
variables of the state, and is at the sort of its
variable. -/
def EntSortsL (ν : ℕ → H) (ρ : H) (z : List (ℕ × Bool) × NodeW R₀) : Prop :=
  (∀ e ∈ z.2.2.2.2, e.2.2 < nVars z.2.1 ∧ e.1.VarsBelow (nVars z.2.1)) ∧
    ∀ e ∈ z.2.2.2.2, EntSortAt T X ws st P ν z.2.1 ρ e

variable {T X ws wp st tw P segs e0 addr ent rr}

/-! ## Rotations and tensor products -/

/-- **A rotation keeps the entries at their sorts**: it keeps the entries, and the rotated state read at `ρ'` is the
state read at the left lift of the word of the moved port. -/
theorem entSortsL_rot {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R₀} {ν : ℕ → H} {ρ' : H}
    (h : EntSortsL T X ws st P ν (leftLift T.σ (portWordLetters X ws addr p) ρ') (p :: row, x)) :
    EntSortsL T X ws st P ν ρ' (row ++ [p], rotNodeW segs e0 addr p row x) := by
  obtain ⟨hv, hE⟩ := h
  have hn : nVars (rotNodeW segs e0 addr p row x).1 = nVars x.1 := by
    show (CExpr.varKinds (rotNode e0 addr p row x.1)).length = _
    rw [varKinds_rotNode]
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rw [hn]
    exact hv e he
  · intro a l hl t' ht'
    rw [rotNodeW_fst, varLifts_rotNode] at hl
    have := hE e he a l hl t' ht'
    rwa [rotNodeW_fst, leafTwAt_rotNode]

/-- **Rotations keep the entries at their sorts**, from the right lift before them (`rotLiftBack`). -/
theorem entSortsL_rotKW {ν : ℕ → H} : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R₀) (ρ : H),
    EntSortsL T X ws st P ν (rotLiftBack T X ws addr k s.1 ρ) s →
      EntSortsL T X ws st P ν ρ (rotKW segs e0 addr k s)
  | 0, _, _, h => h
  | _ + 1, ([], _), _, h => h
  | k + 1, (p :: row, x), ρ, h => by
      rw [rotKW]
      exact entSortsL_rotKW k _ ρ (entSortsL_rot h)

/-- **A tensor product keeps the entries at their sorts**: the first arm read at the left lift of the row of the
second, the second at the lift of the product. -/
theorem entSortsL_tensor {x y : List (ℕ × Bool) × NodeW R₀} (hout : OutOK X ws addr y.1 y.2) {ν : ℕ → H} {ρ : H}
    (hx : EntSortsL T X ws st P ν (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) x)
    (hy : EntSortsL T X ws st P ν ρ y) :
    EntSortsL T X ws st P ν ρ (x.1 ++ y.1, tensorW x.2 y.2) := by
  obtain ⟨vx, Ex⟩ := hx
  obtain ⟨vy, Ey⟩ := hy
  have hout' : outLettersC X ws y.2.1 = rowWordLetters X ws addr y.1 := hout
  have hlf : ∀ ρ : H, (varLifts T X ws x.2.1 ρ).length = nVars x.2.1 := fun ρ => by
    rw [length_varLifts, length_liftVarKinds]
  have hn : nVars (tensorW x.2 y.2).1 = nVars x.2.1 + nVars y.2.1 := by
    show (CExpr.varKinds x.2.1 ++ CExpr.varKinds y.2.1).length = _
    rw [List.length_append]
  have hlo := CExpr.length_occLifts (outPC T X ws) ((outPC T X ws y.2.1)⁻¹ * ρ) x.2.1
  have hLx : ∀ j < nVars x.2.1, leafTwAt T X ws (tensorW x.2 y.2).1 ρ j =
      leafTwAt T X ws x.2.1 (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) j := by
    intro j hj
    show leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ j = _
    simp only [leafTwAt, CExpr.occLifts]
    rw [List.getD_append _ _ _ _ (by unfold nVars at hj; omega), ← hout']
    rfl
  have hLy : ∀ j < nVars y.2.1, leafTwAt T X ws (tensorW x.2 y.2).1 ρ (j + nVars x.2.1) =
      leafTwAt T X ws y.2.1 ρ j := by
    intro j _
    show leafTwAt T X ws (.tensor x.2.1 y.2.1) ρ _ = _
    simp only [leafTwAt, CExpr.occLifts]
    have hlo' : (CExpr.occLifts (outPC T X ws) ((outPC T X ws y.2.1)⁻¹ * ρ) x.2.1).length = nVars x.2.1 := hlo
    rw [← hlo', Nat.add_comm, getD_append_length_add]
  have hvl : varLifts T X ws (tensorW x.2 y.2).1 ρ =
      varLifts T X ws x.2.1 (leftLift T.σ (rowWordLetters X ws addr y.1) ρ) ++ varLifts T X ws y.2.1 ρ := by
    show varLifts T X ws (.tensor x.2.1 y.2.1) ρ = _
    rw [varLifts_tensor, hout']
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · rw [hn]
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h1, h2⟩ := vx e he
      exact ⟨by omega, AccTerm.VarsBelow.mono (by omega) _ h2⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨h1, h2⟩ := vy e' he'
      refine ⟨show e'.2.2 + (CExpr.varKinds x.2.1).length < _ by unfold nVars at h1 ⊢; omega, ?_⟩
      exact AccTerm.varsBelow_shift (nVars x.2.1) _ _ h2
  · intro a l hl t' ht'
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h1, h2⟩ := vx e he
      rw [hvl, List.getElem?_append_left (by rw [hlf]; exact h1)] at hl
      have := Ex e he a l hl t' ht'
      rwa [AccTerm.eval_congr_leaves hLx ν _ h2]
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨h1, h2⟩ := vy e' he'
      have hl' : (varLifts T X ws y.2.1 ρ)[e'.2.2]? = some (some a, l) := by
        rw [hvl, List.getElem?_append_right (by rw [hlf]; show nVars x.2.1 ≤ e'.2.2 + nVars x.2.1; omega),
          hlf] at hl
        simpa [nVars] using hl
      have := Ey e' he' a l hl' t' ht'
      show RT.letterSort (T.lo ((st t'.2.1).1 * ((AccTerm.shift (nVars x.2.1) e'.1).eval
        (leafTwAt T X ws (tensorW x.2 y.2).1 ρ) ν)⁻¹) (st t'.2.1).2) = _
      rw [AccTerm.eval_shift, AccTerm.eval_congr_leaves hLy ν _ h2]
      exact this

/-! ## The cap -/

variable (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
  (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
  (empty : ws.word e0 = [])
  (rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)
  (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
  (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt P j b = [t'] →
    TypesPort T X.letterOf st tw P (j, b) u →
      RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))

include hsortR hone in
/-- **A member typing a port of one letter at a lift carries the start sort of the letter to its sort there.** -/
theorem sort_of_typesPort_one {j : ℕ} {b : Bool} {t' : DecoLetter} (hw : decoWordAt P j b = [t']) (l₀ u : H)
    (h : TypesPort T X.letterOf st tw P (j, b) (l₀ * u)) :
    RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo l₀ (X.letterOf t'.1)) := by
  have h1 := hsortR _ _ _ _ l₀ (hone j b _ t' hw h)
  rwa [show (st t'.2.1).1 * (l₀ * u)⁻¹ * l₀ = (st t'.2.1).1 * u⁻¹ by group, one_mul] at h1

/-- **The members of the pairs of runs of a cap read the variables of the state.** -/
theorem varsBelow_capPairs {p' : ℕ × Bool} {x : NodeW R₀} {n : ℕ}
    (hmem : ∀ ms ∈ x.2.1, ∀ m ∈ ms, m.VarsBelow n) :
    ∀ q ∈ capPairs ent p' x, q.1.VarsBelow n ∧ q.2.VarsBelow n := by
  have hhead : ∀ (l : List (List AccTerm)), (∀ ms ∈ l, ∀ m ∈ ms, m.VarsBelow n) →
      ∀ a ∈ l.headD [], a.VarsBelow n := by
    intro l hl a ha
    cases l with
    | nil => simp at ha
    | cons u t => exact hl u List.mem_cons_self a ha
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have h2 := (List.of_mem_zip hr).2
  have ha := hhead _ hmem _ (List.of_mem_zip h2).1
  have hb := hhead _ (fun ms hms => hmem ms (List.mem_of_mem_drop hms)) _
    (List.mem_reverse.mp (List.of_mem_zip h2).2)
  by_cases h1 : r.1 = true
  · simp only [h1, ↓reduceIte]
    exact ⟨ha, hb⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hb, ha⟩

include hmate hseg hsortR hone in
/-- **A cap keeps the entries at their sorts** Lemmas 13.27, 14.34 and 14.37: at values of the frames solving
the equations of the cap at the leaves of the state, when the runs of the cap state are typed at the lifts of its row.
The substitutions are invisible; every read entry repeats an entry at the entering letter of its pair, and both runs of
the pair type the letter of the run of the first port from its lift. -/
theorem entSortsL_capNode {p' : ℕ × Bool} {rest : List (ℕ × Bool)} {x : NodeW R₀}
    (hlens : List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) ((p'.1, !p'.2) :: p' :: rest) x.2.1)
    (hRk : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: rest) x)
    (hle : (ent (p'.1, !p'.2)).length = (x.2.1.headD []).length)
    (hmE : ∀ i < (x.2.1.headD []).length,
      (ent p').getD ((x.2.1.headD []).length - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (hmR : ∀ i < (x.2.1.headD []).length, rr p' ((x.2.1.headD []).length - 1 - i) = rr (p'.1, !p'.2) i)
    (hmv : MemVarsIn (((p'.1, !p'.2) :: p' :: rest), x)) {ρ : H} {ν : ℕ → H}
    (hsol : ∀ q ∈ capFrameEqs (capPairs ent p' x), ν q.1 = q.2.eval (leafTwAt T X ws x.1 ρ) ν)
    (hcT : PortsTypedL T X ws st tw P segs addr ν ρ ((p'.1, !p'.2) :: p' :: rest, x))
    (h : EntSortsL T X ws st P ν ρ ((p'.1, !p'.2) :: p' :: rest, x)) :
    EntSortsL T X ws st P ν ρ (rest, capNodeW segs e0 addr ent p' rest x) := by
  obtain ⟨ms0, ms1, mss, hx, h0, h1', -⟩ : ∃ ms0 ms1 mss, x.2.1 = ms0 :: ms1 :: mss ∧
      ms0.length = (portSegsW segs (p'.1, !p'.2)).length ∧ ms1.length = (portSegsW segs p').length ∧
      List.Forall₂ (fun q ms => ms.length = (portSegsW segs q).length) rest mss := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hlens; cases hlens
    | cons ms0 t =>
        cases t with
        | nil => rw [h'] at hlens; cases hlens with | cons _ b => cases b
        | cons ms1 mss =>
            rw [h'] at hlens
            cases hlens with
            | cons a b => cases b with | cons c d => exact ⟨ms0, ms1, mss, rfl, a, c, d⟩
  have hdualLen : (portSegsW segs (p'.1, !p'.2)).length = (portSegsW segs p').length := by
    rw [portSegsW_dual]
    simp
  have h1 : ms1.length = ms0.length := by rw [h1', ← hdualLen, ← h0]
  have hx0 : x.2.1.headD [] = ms0 := by rw [hx]; rfl
  have hx1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hx]; rfl
  have hn : ms0.length = (segs p'.1).length := by rw [h0, length_portSegsW]
  rw [hx0] at hle hmE hmR
  obtain ⟨hPR, hND, -, -⟩ := capPairs_ranked ent rd rankOf rr p' rest x hRk ms0.length (by rw [hx0])
    (by rw [hx1, h1]) hle hmE hmR
  set lf := leafTwAt T X ws x.1 ρ with hlf
  have hsolF : ∀ q ∈ capFrameEqs (framePairs (capPairs ent p' x)), ν q.1 = q.2.eval lf ν := by
    rw [← capFrameEqs_framePairs _ _ le_rfl hND]
    exact hsol
  have hinv : ∀ c, (capSubst (capPairs ent p' x) c).eval lf ν = c.eval lf ν := by
    intro c
    rw [capSubst_framePairs _ _ le_rfl hND]
    exact capSubst_solved rankOf lf ν _ _ le_rfl hPR hND hsolF c
  have hmem : ∀ ms ∈ x.2.1, ∀ m ∈ ms, m.VarsBelow (nVars x.1) := hmv
  obtain ⟨hv, hE⟩ := h
  -- both runs of a pair type the letter of the run of the first port from its lift
  have hκ : rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 1 =
      wordPerm T.σ (segsLetters X.letterOf P (portSegsW segs (p'.1, !p'.2))) *
        rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 0 := by
    simp only [rowPortLift, List.drop_zero, List.drop_one, List.tail_cons]
    rw [rowWordLetters_cons X ws addr (p'.1, !p'.2), leftLift_append, ← hseg (p'.1, !p'.2)]
    simp only [leftLift]
    group
  set l0 := rowPortLift T X ws addr ((p'.1, !p'.2) :: p' :: rest) ρ 0 with hl0
  have typA : ∀ i < ms0.length, SegTyped T X.letterOf st tw P (portSegsW segs (p'.1, !p'.2)) l0 i
      ((ms0.getD i .one).eval lf ν) := by
    intro i hi
    have := hcT 0 i ⟨by simp, by simpa [hx] using hi⟩
    simpa [StRun, hx] using this
  have typB : ∀ i < ms0.length, SegTyped T X.letterOf st tw P (portSegsW segs (p'.1, !p'.2)) l0 i
      ((ms1.getD (ms0.length - 1 - i) .one).eval lf ν) := by
    intro i hi
    have hb := hcT 1 (ms0.length - 1 - i) ⟨by simp, by simp [hx, h1]; omega⟩
    simp only [StRun, hx, List.getD_cons_succ, List.getD_cons_zero] at hb
    rw [hκ] at hb
    have hj : ms0.length - 1 - i < (portSegsW segs p').length := by omega
    have hd := segTyped_dual T X.letterOf st tw P hmate (portSegsW segs p') l0 hj
      ((ms1.getD (ms0.length - 1 - i) .one).eval lf ν)
    rw [← portSegsW_dual, show (portSegsW segs p').length - 1 - (ms0.length - 1 - i) = i by omega] at hd
    exact hd.mpr hb
  have pairSort : ∀ i < ms0.length, ∀ t' : DecoLetter,
      decoWordAt P ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1
        ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).2 = [t'] →
      RT.letterSort (T.lo ((st t'.2.1).1 * ((ms0.getD i .one).eval lf ν)⁻¹) (st t'.2.1).2) =
          RT.letterSort (T.lo (wordPerm T.σ (segsLetters X.letterOf P ((portSegsW segs (p'.1, !p'.2)).take i)) *
            l0) (X.letterOf t'.1)) ∧
        RT.letterSort (T.lo ((st t'.2.1).1 * ((ms1.getD (ms0.length - 1 - i) .one).eval lf ν)⁻¹)
            (st t'.2.1).2) =
          RT.letterSort (T.lo (wordPerm T.σ (segsLetters X.letterOf P ((portSegsW segs (p'.1, !p'.2)).take i)) *
            l0) (X.letterOf t'.1)) := by
    intro i hi t' hw
    exact ⟨sort_of_typesPort_one hsortR hone hw _ _ (typA i hi),
      sort_of_typesPort_one hsortR hone hw _ _ (typB i hi)⟩
  have hnv : nVars (capNodeW segs e0 addr ent p' rest x).1 = nVars x.1 := by
    show (CExpr.varKinds (capNode e0 addr p' rest x.1)).length = _
    rw [varKinds_capNode]
  have hpairs := varsBelow_capPairs (ent := ent) (p' := p') hmem
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [hnv]
    refine ⟨?_, AccTerm.varsBelow_capSubst _ _ le_rfl hpairs _ ?_⟩
    · rcases List.mem_append.mp he' with he' | he'
      · exact (hv e' he').1
      · obtain ⟨t, ht, hvt⟩ := readEntries_var segs ent he'
        rw [hvt]
        exact (hv t ht).1
    · rcases List.mem_append.mp he' with he' | he'
      · exact (hv e' he').2
      · obtain ⟨i, -, hie⟩ := List.mem_filterMap.mp he'
        obtain ⟨t, ht, a', b', cE, cL, -, rfl, hcase⟩ := readEntry_spec segs ent hie
        have ha' : a'.VarsBelow (nVars x.1) ∧ b'.VarsBelow (nVars x.1) := by
          have gl : ∀ (l : List AccTerm), (∀ m ∈ l, m.VarsBelow (nVars x.1)) → ∀ j,
              (l.getD j .one).VarsBelow (nVars x.1) := fun l hl j =>
            AccTerm.varsBelow_getD_getD (mss := [l]) (by simpa using hl) 0 j
          have hm0 : ∀ m ∈ ms0, m.VarsBelow (nVars x.1) := hmem ms0 (by rw [hx]; simp)
          have hm1 : ∀ m ∈ ms1.reverse, m.VarsBelow (nVars x.1) := fun m hm =>
            hmem ms1 (by rw [hx]; simp) m (List.mem_reverse.mp hm)
          rw [hx0, hx1] at hcase
          rcases hcase with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
          · exact ⟨gl _ hm0 i, gl _ hm1 i⟩
          · exact ⟨gl _ hm1 i, gl _ hm0 i⟩
        exact ⟨⟨(hv t ht).2, ha'.1⟩, ha'.2⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    intro a l hl t' ht'
    rw [capNodeW_fst', varLifts_capNode] at hl
    show RT.letterSort (T.lo ((st t'.2.1).1 * ((capSubst (capPairs ent p' x) e'.1).eval
      (leafTwAt T X ws (capNode e0 addr p' rest x.1) ρ) ν)⁻¹) (st t'.2.1).2) = _
    rw [leafTwAt_capNode, ← hlf, hinv]
    rcases List.mem_append.mp he' with he' | he'
    · exact hE e' he' a l hl t' ht'
    · obtain ⟨i, hir, hie⟩ := List.mem_filterMap.mp he'
      have hi : i < ms0.length := by rw [← hx0]; exact List.mem_range.mp hir
      have hi' : i < (segs p'.1).length := by omega
      obtain ⟨t, ht, a', b', cE, cL, htE, rfl, hcase⟩ := readEntry_spec segs ent hie
      have hpw := portSegsW_pair segs p' hi'
      rw [← hn] at hpw
      set sP := (portSegsW segs p').getD (ms0.length - 1 - i) (0, false) with hsP
      rw [hx0, hx1, h1] at hcase
      have hrev : ms1.reverse.getD i .one = ms1.getD (ms0.length - 1 - i) .one := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), h1]
      have hmem' := hE t ht a l hl
      simp only [AccTerm.eval]
      rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · -- the entering run is in the first port
        have hwL : decoWordAt P sP.1 sP.2 = [t'] := ht'
        have hwE : decoWordAt P sP.1 (!sP.2) = [DecoLetter.dual t'] := by
          rw [decoWordAt_not, hwL]
          rfl
        have hold := hmem' (DecoLetter.dual t') (by rw [htE]; simp only [runLetterW, hpw]; exact hwE)
        obtain ⟨sa, sb⟩ := pairSort i hi (DecoLetter.dual t') (by rw [hpw]; exact hwE)
        rw [hrev]
        exact sort_readEntry T hsortR (st t'.2.1) _ _ _ _ l _ a sa sb hold
      · -- the entering run is in the second port
        have hwL : decoWordAt P sP.1 (!sP.2) = [t'] := by
          have := ht'
          simp only [runLetterW, hpw] at this
          exact this
        have hwE : decoWordAt P sP.1 sP.2 = [DecoLetter.dual t'] := by
          have := decoWordAt_not (P := P) sP.1 (!sP.2)
          rw [Bool.not_not, hwL] at this
          exact this
        have hold := hmem' (DecoLetter.dual t') (by rw [htE]; exact hwE)
        obtain ⟨sa, sb⟩ := pairSort i hi t' (by rw [hpw]; exact hwL)
        rw [hrev]
        exact sort_readEntry T hsortR (st t'.2.1) _ _ _ _ l _ a sb sa hold

include hmate hseg mE mR entLen hsortR hone in
/-- **The cap of a ranked marked state in order whose first two ports are the two ends of a ribbon keeps the entries at
their sorts**, at its right lift, when the runs of the state are typed at the lifts of its row and the values of the
frames solve the equations of the cap at the leaves of the state. -/
theorem entSortsL_capRotated {e : ℕ} {b : Bool} {t : List (ℕ × Bool) × (NodeW R₀ × StartMarks)}
    (hrow : t.1 = (e, b) :: (e, !b) :: t.1.drop 2) (ht : ElimInv T X ws wp st tw P segs addr ent rr t)
    (hrk : RankInv ent rd rankOf rr t.1 t.2.1) {ρ : H} {ν : ℕ → H}
    (hsol : ∀ q ∈ capFrameEqs (capPairs ent (e, !b) t.2.1), ν q.1 = q.2.eval (leafTwAt T X ws t.2.1.1 ρ) ν)
    (hcT : PortsTypedL T X ws st tw P segs addr ν ρ (mapSnd Prod.fst t))
    (h : EntSortsL T X ws st P ν ρ (mapSnd Prod.fst t)) :
    EntSortsL T X ws st P ν ρ (t.1.drop 2, capNodeW segs e0 addr ent (e, !b) (t.1.drop 2) t.2.1) := by
  obtain ⟨hS, hmv⟩ := ht
  have hrow' : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [Bool.not_not]
    exact hrow
  set rest := t.1.drop 2 with hrest
  have hl := hS.2.2.2.2.1
  unfold Lens at hl
  have hl' : List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
      (((e, !b).1, !(e, !b).2) :: (e, !b) :: rest) t.2.1.2.1 := by
    rw [← hrow']
    exact hl
  have hl0 : (t.2.1.2.1.headD []).length = (segs e).length := by
    cases h' : t.2.1.2.1 with
    | nil => rw [h'] at hl'; cases hl'
    | cons a u => rw [h'] at hl'; cases hl' with | cons c _ => exact c
  have hrk' : RankInv ent rd rankOf rr (((e, !b).1, !(e, !b).2) :: (e, !b) :: rest) t.2.1 := by
    rw [← hrow']
    exact hrk
  have hcT' : PortsTypedL T X ws st tw P segs addr ν ρ ((((e, !b).1, !(e, !b).2) :: (e, !b) :: rest), t.2.1) := by
    rw [← hrow']
    exact hcT
  have h' : EntSortsL T X ws st P ν ρ ((((e, !b).1, !(e, !b).2) :: (e, !b) :: rest), t.2.1) := by
    rw [← hrow']
    exact h
  have hmv' : MemVarsIn ((((e, !b).1, !(e, !b).2) :: (e, !b) :: rest), t.2.1) := hmv
  exact entSortsL_capNode hmate hseg rd rankOf hsortR hone ((lens_iff segs _ _).mpr hl') hrk'
    (by rw [entLen, hl0]) (fun i hi => by rw [hl0] at hi ⊢; exact mE e (!b) i hi)
    (fun i hi => by rw [hl0] at hi ⊢; exact mR e (!b) i hi) hmv' hsol hcT' h'

/-! ## The elimination -/

include hmate hseg empty mE mR entLen hsortR hone in
/-- **One step of the elimination keeps the entries at their sorts** (Lemmas 13.25, 13.27 and 14.34): from the
nodes at the lifts pulled back from the lifts `lam` after the step, when the values of the frames solve the equations
of the step at the leaves of its cap state and the runs of its cap state are typed at its lift. -/
theorem entSortsL_elimStepM (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hI : ∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) (hpn : (nodes.flatMap Prod.fst).Nodup)
    (lam : List (ℕ × Bool) → H) {ν : ℕ → H}
    (hsol : ∀ q ∈ withLeaf (stepLeafAt T X ws segs e0 addr ent lam (nodes.map (mapSnd Prod.fst)))
      (stepFrameEqs segs e0 addr ent (nodes.map (mapSnd Prod.fst))), ν q.1 = q.2.1.eval q.2.2 ν)
    (hcap : CapPortsStepL T X ws st tw P segs e0 addr ent ν lam (nodes.map (mapSnd Prod.fst)))
    (hE : ∀ s ∈ nodes, EntSortsL T X ws st P ν
      (stepLiftBack T X ws segs e0 addr ent lam (nodes.map (mapSnd Prod.fst)) s.1) (mapSnd Prod.fst s)) :
    ∀ s ∈ elimStepM segs ent e0 addr nodes, EntSortsL T X ws st P ν (lam s.1) (mapSnd Prod.fst s) := by
  obtain ⟨hn, hnd⟩ := hN
  have hrank : ∀ s ∈ nodes, RankInv ent rd rankOf rr s.1 s.2.1 := fun s hs =>
    (hn (mapSnd Prod.fst s) (List.mem_map_of_mem hs)).2
  have hsol' := solves_of_withLeaf hsol
  clear hsol
  revert hsol' hcap hE
  unfold stepLeafAt stepFrameEqs elimStepM CapPortsStepL stepLiftBack
  rw [fuseSplit_mapSnd, capSplit_mapSnd]
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · intro _ hE _
      exact hE
    · intro hcap hE hsol
      dsimp only [Option.map_some, Option.map_none] at hsol hcap hE ⊢
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
      have hpn' : (x.1 ++ rest.flatMap Prod.fst).Nodup := by
        simpa [List.flatMap_cons] using hpn.perm (perm.flatMap_right Prod.fst)
      obtain ⟨it, rt, hrow⟩ := loop_capState hmate hseg empty rd rankOf p.1 p.2 hR' (hI x hxm) (hrank x hxm)
      set t := rotKM segs e0 addr (x.1.idxOf (p.1, p.2)) x with ht
      have hcM : (capLoopW segs e0 addr ent p.1 p.2 (mapSnd Prod.fst x)).1 =
          (capLoopM segs ent e0 addr p.1 p.2 x).1 := by
        rw [← capLoopM_map]
      rw [hcM] at hsol hcap
      have hEx := hE x hxm
      simp only [↓reduceIte] at hEx
      rw [hcM] at hEx
      have hEt : EntSortsL T X ws st P ν (lam (capLoopM segs ent e0 addr p.1 p.2 x).1) (mapSnd Prod.fst t) := by
        rw [ht, rotKM_map]
        exact entSortsL_rotKW _ _ _ hEx
      have hcT : PortsTypedL T X ws st tw P segs addr ν (lam (capLoopM segs ent e0 addr p.1 p.2 x).1)
          (mapSnd Prod.fst t) := by
        rw [ht, rotKM_map]
        exact hcap
      have hC := entSortsL_capRotated (e0 := e0) hmate hseg rd rankOf mE mR entLen hsortR hone hrow it rt
        (by rw [ht, rotKM_snd]; exact hsol) hcT hEt
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hC
      · have hs' := perm.symm.subset (List.mem_cons_of_mem _ hs)
        have := hE s hs'
        simp only [row_ne_of_nodup hpn' hp hs, ↓reduceIte] at this
        exact this
  · intro hcap hE hsol
    dsimp only [Option.map_some, Option.map_none] at hsol hcap hE ⊢
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
    have hym : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpn' : (x.1 ++ (y.1 ++ rest.flatMap Prod.fst)).Nodup := by
      simpa [List.flatMap_cons] using hpn.perm (perm.flatMap_right Prod.fst)
    have hyx : y.1 ≠ x.1 := by
      intro he
      exact (List.nodup_append.mp hpn').2.2 p hp p (List.mem_append_left _ (he ▸ hp)) rfl
    have hpn'' : (y.1 ++ rest.flatMap Prod.fst).Nodup := (List.nodup_append.mp hpn').2.1
    have hpnx : (x.1 ++ rest.flatMap Prod.fst).Nodup :=
      hpn'.sublist ((List.sublist_append_right _ _).append_left _)
    have perm' := perm.map (mapSnd Prod.fst)
    have hnd' : (allFrames ent ((x :: y :: rest).map (mapSnd Prod.fst))).Nodup :=
      (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R₀ => rowFrames ent s.1 s.2.2.1) perm').nodup_iff.mp
        hnd
    simp only [allFrames, List.map_cons, List.flatMap_cons] at hnd'
    have dxy : ∀ j ∈ rowFrames ent x.1 x.2.1.2.1, j ∉ rowFrames ent y.1 y.2.1.2.1 := fun j hj hj' =>
      (List.nodup_append.mp hnd').2.2 j hj j (List.mem_append_left _ hj') rfl
    obtain ⟨it, rt, hrow⟩ := fuse_capState hmate hseg empty rd rankOf p.1 p.2 hp hq (hI x hxm) (hI y hym)
      (hrank x hxm) (hrank y hym) dxy rfl
    obtain ⟨ix, iy, -⟩ := fuse_parts hmate hseg empty p.1 p.2 (hI x hxm) (hI y hym) rfl rfl
    set x' := rotKM segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x with hx'
    set y' := rotKM segs e0 addr (y.1.idxOf (p.1, !p.2)) y with hy'
    set u : List (ℕ × Bool) × (NodeW R₀ × StartMarks) :=
      (x'.1 ++ y'.1, (tensorW x'.2.1 y'.2.1, tensorMarks x'.2.1.1 x'.2.2 y'.2.2)) with hu
    set t := rotKM segs e0 addr (x'.1.length - 1) u with ht
    have hx'1 : x'.1 = (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) (mapSnd Prod.fst x)).1 := rotKM_fst _ _ _ _ _
    have hy'1 : y'.1 = (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) (mapSnd Prod.fst y)).1 := rotKM_fst _ _ _ _ _
    have hWt : mapSnd Prod.fst t =
        rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) (mapSnd Prod.fst x)).1.length - 1)
          ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) (mapSnd Prod.fst x)).1 ++
              (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) (mapSnd Prod.fst y)).1,
            tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) (mapSnd Prod.fst x)).2
              (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) (mapSnd Prod.fst y)).2) := by
      rw [ht, rotKM_map]
      show rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2.1 y'.2.1) = _
      rw [hx', hy', rotKM_fst, rotKM_fst, rotKM_snd, rotKM_snd]
    have e2 : t.2.1 = (mapSnd Prod.fst t).2 := rfl
    have hfM : (fuseNodesW segs e0 addr ent p.1 p.2 (mapSnd Prod.fst x) (mapSnd Prod.fst y)).1 =
        (fuseNodesM segs ent e0 addr p.1 p.2 x y).1 := by
      rw [← fuseNodesM_map]
    rw [hfM] at hsol hcap
    have hfl : fuseLiftBack T X ws segs e0 addr ent lam p (mapSnd Prod.fst x) (mapSnd Prod.fst y) =
        rotLiftBack T X ws addr (x'.1.length - 1) u.1 (lam (fuseNodesM segs ent e0 addr p.1 p.2 x y).1) := by
      simp only [fuseLiftBack, hfM, hx'1, hy'1, hu]
    have hEx := hE x hxm
    simp only [↓reduceIte] at hEx
    rw [hfl, ← hy'1] at hEx
    have hEy := hE y hym
    simp only [hyx, ↓reduceIte] at hEy
    rw [hfl] at hEy
    have hEx' : EntSortsL T X ws st P ν (leftLift T.σ (rowWordLetters X ws addr y'.1)
        (rotLiftBack T X ws addr (x'.1.length - 1) u.1 (lam (fuseNodesM segs ent e0 addr p.1 p.2 x y).1)))
        (mapSnd Prod.fst x') := by
      rw [hx', rotKM_map]
      exact entSortsL_rotKW _ _ _ hEx
    have hEy' : EntSortsL T X ws st P ν
        (rotLiftBack T X ws addr (x'.1.length - 1) u.1 (lam (fuseNodesM segs ent e0 addr p.1 p.2 x y).1))
        (mapSnd Prod.fst y') := by
      rw [hy', rotKM_map]
      exact entSortsL_rotKW _ _ _ hEy
    have hEu : EntSortsL T X ws st P ν
        (rotLiftBack T X ws addr (x'.1.length - 1) u.1 (lam (fuseNodesM segs ent e0 addr p.1 p.2 x y).1))
        (mapSnd Prod.fst u) :=
      entSortsL_tensor (x := mapSnd Prod.fst x') (y := mapSnd Prod.fst y') iy.1.2.2.1 hEx' hEy'
    have hEt : EntSortsL T X ws st P ν (lam (fuseNodesM segs ent e0 addr p.1 p.2 x y).1) (mapSnd Prod.fst t) := by
      rw [ht, rotKM_map]
      exact entSortsL_rotKW _ _ _ hEu
    have hcT : PortsTypedL T X ws st tw P segs addr ν (lam (fuseNodesM segs ent e0 addr p.1 p.2 x y).1)
        (mapSnd Prod.fst t) := by
      rw [hWt]
      exact hcap
    have hC := entSortsL_capRotated (e0 := e0) hmate hseg rd rankOf mE mR entLen hsortR hone hrow it rt
      (by rw [e2, hWt]; exact hsol) hcT hEt
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hC
    · have hs' := perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
      have := hE s hs'
      simp only [row_ne_of_nodup hpnx hp hs, row_ne_of_nodup hpn'' hq hs, ↓reduceIte] at this
      exact this

include hmate hseg empty mE mR entLen hsortR hone in
/-- **The elimination keeps the entries at their sorts** (Lemmas 13.25, 13.27 and 14.34): from the nodes at the
lifts of the elimination to the nodes at its end at the lift one, when the values of the frames solve the equations of
the elimination at the leaves of its cap states and the runs of its cap states are typed at their lifts. -/
theorem entSortsL_eliminateM {ν : ℕ → H} :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks))),
    NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)) →
    (∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) → (nodes.flatMap Prod.fst).Nodup →
    (∀ q ∈ elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) k (nodes.map (mapSnd Prod.fst)),
      ν q.1 = q.2.1.eval q.2.2 ν) →
    CapPortsAllL T X ws st tw P segs e0 addr ent ν k (nodes.map (mapSnd Prod.fst)) →
    (∀ s ∈ nodes, EntSortsL T X ws st P ν
      (elimLift T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)) s.1) (mapSnd Prod.fst s)) →
      ∀ s ∈ eliminateM segs ent e0 addr k nodes, EntSortsL T X ws st P ν 1 (mapSnd Prod.fst s)
  | 0, _, _, _, _, _, _, hE => hE
  | k + 1, nodes, hN, hI, hpn, hsol, hcap, hE => by
      have hN' : NInv ent rd rankOf rr segs ((elimStepM segs ent e0 addr nodes).map (mapSnd Prod.fst)) := by
        rw [elimStepM_map]
        exact (nInv_elimStepW ent rd rankOf rr segs e0 addr mE mR entLen _ hN).2
      have hI' := elimInv_elimStepM hmate hseg empty rd rankOf mE mR entLen nodes hN hI
      have hpn' : ((elimStepM segs ent e0 addr nodes).flatMap Prod.fst).Nodup := by
        rw [← flatMap_fst_mapSnd Prod.fst, elimStepM_map]
        exact portsNodup_elimStepW _ (by rw [flatMap_fst_mapSnd]; exact hpn)
      have hsol1 : ∀ q ∈ withLeaf (elimLeaf T X ws segs e0 addr ent k (nodes.map (mapSnd Prod.fst)))
          (stepFrameEqs segs e0 addr ent (nodes.map (mapSnd Prod.fst))), ν q.1 = q.2.1.eval q.2.2 ν :=
        fun q hq => hsol q (List.mem_append_left _ hq)
      have hsol2 : ∀ q ∈ elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) k
          ((elimStepM segs ent e0 addr nodes).map (mapSnd Prod.fst)), ν q.1 = q.2.1.eval q.2.2 ν := by
        rw [elimStepM_map]
        exact fun q hq => hsol q (List.mem_append_right _ hq)
      have hcap2 : CapPortsAllL T X ws st tw P segs e0 addr ent ν k
          ((elimStepM segs ent e0 addr nodes).map (mapSnd Prod.fst)) := by
        rw [elimStepM_map]
        exact hcap.2
      have hstep := entSortsL_elimStepM hmate hseg empty rd rankOf mE mR entLen hsortR hone nodes hN hI hpn
        (elimLift T X ws segs e0 addr ent k (elimStepW segs e0 addr ent (nodes.map (mapSnd Prod.fst)))) hsol1
        hcap.1 hE
      refine entSortsL_eliminateM k _ hN' hI' hpn' hsol2 hcap2 fun s hs => ?_
      rw [elimStepM_map]
      exact hstep s hs

include empty in
/-- **The closure of nodes with empty rows has its entries at their sorts at the lift one** when the nodes have. -/
theorem entSortsL_closeNodesM {ν : ℕ → H} : ∀ nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)),
    (∀ s ∈ nodes, StOK T X ws wp st tw P segs addr ent rr s) → (∀ s ∈ nodes, s.1 = []) →
    (∀ s ∈ nodes, EntSortsL T X ws st P ν 1 (mapSnd Prod.fst s)) →
      EntSortsL T X ws st P ν 1 ([], (closeNodesM e0 nodes).1)
  | [], _, _, _ => ⟨fun e he => absurd he (by simp [closeNodesM]), fun e he => absurd he (by simp [closeNodesM])⟩
  | x :: rest, hS, hrows, hE => by
      have hc := stOK_closeNodesM empty rest fun s hs => hS s (List.mem_cons_of_mem _ hs)
      have hnil : rest.flatMap Prod.fst = [] :=
        List.flatMap_eq_nil_iff.mpr fun s hs => hrows s (List.mem_cons_of_mem _ hs)
      have hout : OutOK X ws addr [] (closeNodesM e0 rest).1 := by
        have := hc.2.2.1
        rw [hnil] at this
        exact this
      have hw : rowWordLetters X ws addr ([] : List (ℕ × Bool)) = [] := by simp [rowWordLetters, rowWord]
      have hx : EntSortsL T X ws st P ν (leftLift T.σ (rowWordLetters X ws addr ([] : List (ℕ × Bool))) 1)
          ([], x.2.1) := by
        rw [hw, leftLift_nil]
        have := hE x List.mem_cons_self
        rw [show mapSnd Prod.fst x = (x.1, x.2.1) from rfl, hrows x List.mem_cons_self] at this
        exact this
      exact entSortsL_tensor (x := ([], x.2.1)) (y := ([], (closeNodesM e0 rest).1)) hout hx
        (entSortsL_closeNodesM rest (fun s hs => hS s (List.mem_cons_of_mem _ hs))
          (fun s hs => hrows s (List.mem_cons_of_mem _ hs)) fun s hs => hE s (List.mem_cons_of_mem _ hs))

/-- **The variables of an expression read at the lift one are its offsets.** -/
theorem varLifts_one (c : CExpr R₀.signature) : varLifts T X ws c 1 = CExpr.liftOffsets T X ws c := by
  simp [varLifts]

include hmate hseg empty mE mR entLen hsortR hone in
/-- **The carried entries of the elimination at the sorts of their variables** (Lemmas 13.25, 13.27, 14.34 and 14.37):
at the end of an elimination of ranked marked nodes in order, with distinct ports, that empties every row, with the
members read at the leaves of the occurrences of the closure at the lift one and the frames at their twists, `N` above
the ranks of the entering frames of the nodes, every entry of the closure whose word is one letter carries the sort of
the start reader of the label of its letter to the sort of the typed letter of its variable at its offset, when the
initial nodes have their entries at their sorts at the lifts of the elimination and the start variables of the closure
read the start readers of their labels at the lift one. -/
theorem entSortsL_frameTwist (K : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hI : ∀ s ∈ nodes, ElimInv T X ws wp st tw P segs addr ent rr s) (hpn : (nodes.flatMap Prod.fst).Nodup)
    (hrows : ∀ s ∈ eliminateM segs ent e0 addr K nodes, s.1 = [])
    (hreads : ReadsAt T X ws st (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).2
      (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).1.1 1) (N : ℕ)
    (hNb : ∀ j ∈ allFrames ent (nodes.map (mapSnd Prod.fst)), rankOf j < N)
    (hE : ∀ s ∈ nodes, EntSortsL T X ws st P
      (frameTwistL (elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) K
        (nodes.map (mapSnd Prod.fst))) N)
      (elimLift T X ws segs e0 addr ent K (nodes.map (mapSnd Prod.fst)) s.1) (mapSnd Prod.fst s)) :
    ∀ e ∈ (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).1.2.2.2, ∀ (a : Fin R₀.letters) (l : H),
      (CExpr.liftOffsets T X ws (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).1.1)[e.2.2]? =
        some (some a, l) →
      ∀ t' : DecoLetter, decoWordAt P e.2.1.1 e.2.1.2.2 = [t'] →
        RT.letterSort (T.lo ((st t'.2.1).1 * (e.1.eval
          (leafTwAt T X ws (closeNodesM e0 (eliminateM segs ent e0 addr K nodes)).1.1 1)
          (frameTwistL (elimFrameEqsV segs e0 addr ent (elimLeaf T X ws segs e0 addr ent) K
            (nodes.map (mapSnd Prod.fst))) N))⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo l a) := by
  have hfin := elimInv_eliminateM hmate hseg empty rd rankOf mE mR entLen K nodes hN hI
  obtain ⟨-, hcap⟩ := portsTypedL_frameTwist hmate hseg empty rd rankOf mE mR entLen K nodes hN hI hpn hrows hreads
    N hNb
  have hall := entSortsL_eliminateM hmate hseg empty rd rankOf mE mR entLen hsortR hone K nodes hN hI hpn
    (elimFrameTwistV_solves ent rd rankOf rr segs e0 addr mE mR entLen _ K _ hN N hNb) hcap hE
  have hC := entSortsL_closeNodesM empty _ (fun s hs => (hfin s hs).1) hrows hall
  intro e he a l hl t' ht'
  refine hC.2 e he a l ?_ t' ht'
  rw [varLifts_one]
  exact hl

end Fits

end SymPlGH.Record.Direct
