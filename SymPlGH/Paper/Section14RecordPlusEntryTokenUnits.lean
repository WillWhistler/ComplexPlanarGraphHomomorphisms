module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandSites
public import SymPlGH.Even.Direct.Compile.CompileProgramTokens

/-!
# The local tensors and the decoders of an expression from its tokens (Section 14.10; Lemma 14.37)

The local tensors with their legs of a compressed expression (`wrapUnits`) and its decoders (`decoderUnits`) are read
off its postfix tokens by one pass with a stack (`unitStep`). Every entry of the stack is the summary of one
subexpression (`USum`): whether it is a chain of legs, a leg, a leg carrying a variable, its chain flags, whether it
is an occurrence, a composite of an occurrence with a chain of legs, a selection, a tensor product with a selection on
the left or a decoder, and its decoders. The local tensors are written to an output list as they are completed. The
pass over the tokens of an expression pushes its summary and writes its local tensors (`foldl_unitStep_tokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH
open SymPlGH.Evaluation.Odd.Record (CouponSignature)

/-- **The summary of a subexpression** for the local tensors and the decoders. -/
structure USum where
  leg : Bool
  piece : Bool
  read : Bool
  flags : List Bool
  occK : Option ℕ
  ocK : Option ℕ
  ocLeg : Bool
  ocFlags : List Bool
  sel : Option (List Bool)
  tsel : Option (List Bool)
  dc : Option (ℕ × List Bool)
  decs : List (ℕ × List Bool)
  deriving DecidableEq

/-- The summary of an expression with no local tensor of interest. -/
def USum.plain : USum := ⟨false, false, false, [], none, none, false, [], none, none, none, []⟩

/-- A local tensor of the output list: the coupon and the legs of its source and target carrying a variable. -/
abbrev UUnit := ℕ × List Bool × List Bool

/-- **The summary of a composite** from those of its arms, and the local tensor it completes. -/
def combComp (sf sg : USum) : USum × List UUnit :=
  ({ USum.plain with
      ocK := sf.occK
      ocLeg := sf.occK.isSome && sg.leg
      ocFlags := if sf.occK.isSome then sg.flags else []
      dc := match sf.occK, sg.tsel with
        | some k, some m => some (k, m)
        | _, _ => none
      decs := match sf.sel, sg.dc with
        | some _, some km => [km]
        | _, _ => sf.decs ++ sg.decs },
    match sg.ocK with
    | some k => if sf.leg && sg.ocLeg then [(k, sf.flags, sg.ocFlags)] else []
    | none => [])

/-- **The summary of a tensor product** from those of its arms. -/
def combTens (sf sg : USum) : USum :=
  { USum.plain with
    leg := sf.piece && sg.leg
    flags := sf.read :: sg.flags
    tsel := sf.sel
    decs := sf.decs ++ sg.decs }

/-- **One token of the pass**: a leaf pushes its summary, a letter extends the selection on top, a composite and a
tensor product replace the two summaries on top by theirs, a composite writing the local tensor it completes. -/
def unitStep (st : List USum × List UUnit) (t : CToken) : List USum × List UUnit :=
  if t.1 = 0 then ({ USum.plain with occK := some t.2.1 } :: st.1, st.2)
  else if t.1 = 1 then ({ USum.plain with piece := true, read := true } :: st.1, st.2)
  else if t.1 = 3 then ({ USum.plain with leg := true, piece := true } :: st.1, st.2)
  else if t.1 = 6 then ({ USum.plain with piece := true, read := true, sel := some [] } :: st.1, st.2)
  else if t.1 = 7 then
    ({ st.1.getD 0 USum.plain with sel := (st.1.getD 0 USum.plain).sel.map (false :: ·) } :: st.1.drop 1, st.2)
  else if t.1 = 8 then
    ((combComp (st.1.getD 1 USum.plain) (st.1.getD 0 USum.plain)).1 :: st.1.drop 2,
      st.2 ++ (combComp (st.1.getD 1 USum.plain) (st.1.getD 0 USum.plain)).2)
  else if t.1 = 9 then
    (combTens (st.1.getD 1 USum.plain) (st.1.getD 0 USum.plain) :: st.1.drop 2, st.2)
  else (USum.plain :: st.1, st.2)

variable {n : ℕ} {S : CouponSignature n}

/-- The coupon of an occurrence. -/
def occKOf : CExpr S → Option ℕ
  | .occ k => some k.val
  | _ => none

/-- The coupon of a composite of an occurrence with an expression. -/
def ocKOf : CExpr S → Option ℕ
  | .comp (.occ k) _ => some k.val
  | _ => none

/-- Whether the second arm of a composite of an occurrence is a chain of legs. -/
def ocLegOf : CExpr S → Bool
  | .comp (.occ _) g => isLegChain g
  | _ => false

/-- The chain flags of the second arm of a composite of an occurrence. -/
def ocFlagsOf : CExpr S → List Bool
  | .comp (.occ _) g => chainFlags g
  | _ => []

/-- The letters of a selection, one mark each. -/
def selOf : CExpr S → Option (List Bool)
  | .select ls => some (List.replicate ls.length false)
  | _ => none

/-- The letters of the selection on the left of a tensor product, one mark each. -/
def tselOf : CExpr S → Option (List Bool)
  | .tensor (.select ls) _ => some (List.replicate ls.length false)
  | _ => none

/-- The decoder of a composite of an occurrence with a selection beside an expression. -/
def dcOf : CExpr S → Option (ℕ × List Bool)
  | .comp (.occ k) (.tensor (.select ls) _) => some (k.val, List.replicate ls.length false)
  | _ => none

/-- **The summary of an expression.** -/
def usumOf (c : CExpr S) : USum :=
  ⟨isLegChain c, legPiece c, isReadLeg c, chainFlags c, occKOf c, ocKOf c, ocLegOf c, ocFlagsOf c, selOf c, tselOf c,
    dcOf c, (decoderUnits c).map fun p => (p.1.val, List.replicate p.2 false)⟩

/-- The local tensors of an expression in the output list. -/
def unitsOf (c : CExpr S) : List UUnit := (wrapUnits c).map fun u => (u.1.val, u.2)

theorem wrapUnits_legChain : ∀ {c : CExpr S}, isLegChain c = true → wrapUnits c = []
  | .identity _, _ => rfl
  | .tensor l rest, h => by
      simp only [isLegChain, Bool.and_eq_true] at h
      have h2 := wrapUnits_legChain h.2
      cases l <;> simp_all [legPiece, wrapUnits]

theorem occKOf_isSome_iff (c : CExpr S) : (occKOf c).isSome = true ↔ ∃ k, c = .occ k := by
  cases c <;> simp [occKOf]

theorem dcOf_eq_some {g : CExpr S} {km : ℕ × List Bool} (h : dcOf g = some km) :
    ∃ k ls x, g = .comp (.occ k) (.tensor (.select ls) x) ∧ km = (k.val, List.replicate ls.length false) := by
  unfold dcOf at h
  split at h
  · cases h; exact ⟨_, _, _, rfl, rfl⟩
  · cases h

theorem selOf_eq_some {f : CExpr S} {m : List Bool} (h : selOf f = some m) : ∃ ls, f = .select ls := by
  unfold selOf at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem ocKOf_eq_some {g : CExpr S} {k : ℕ} (h : ocKOf g = some k) : ∃ k' g', g = .comp (.occ k') g' ∧ k = k'.val := by
  unfold ocKOf at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl⟩
  · cases h

theorem decoderUnits_comp_gen (f g : CExpr S)
    (h : ∀ ls k ls' x, f = .select ls → g ≠ .comp (.occ k) (.tensor (.select ls') x)) :
    decoderUnits (.comp f g) = decoderUnits f ++ decoderUnits g := by
  rcases f with _ | _ | _ | _ | _ | _ | ls | _ | _
  all_goals try (rcases g with _ | _ | _ | _ | _ | _ | _ | ⟨g1, g2⟩ | _)
  all_goals try (simp [decoderUnits]; done)
  all_goals (rcases g1 with k | _ | _ | _ | _ | _ | _ | _ | _)
  all_goals try (simp [decoderUnits]; done)
  all_goals (rcases g2 with _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, x⟩)
  all_goals try (simp [decoderUnits]; done)
  all_goals (rcases a with _ | _ | _ | _ | _ | _ | ls' | _ | _)
  all_goals try (simp [decoderUnits]; done)
  all_goals exact absurd rfl (h _ _ _ _ rfl)

theorem decoderUnits_comp' (f g : CExpr S) :
    (decoderUnits (.comp f g)).map (fun p => (p.1.val, List.replicate p.2 false)) =
      match selOf f, dcOf g with
      | some _, some km => [km]
      | _, _ => (decoderUnits f).map (fun p => (p.1.val, List.replicate p.2 false)) ++
          (decoderUnits g).map (fun p => (p.1.val, List.replicate p.2 false)) := by
  cases hf : selOf f with
  | none =>
      rw [decoderUnits_comp_gen f g (fun ls k ls' x hfs => by subst hfs; simp [selOf] at hf), List.map_append]
  | some m =>
      cases hg : dcOf g with
      | none =>
          rw [decoderUnits_comp_gen f g (fun ls k ls' x _ hgs => by subst hgs; simp [dcOf] at hg), List.map_append]
      | some km =>
          obtain ⟨ls, rfl⟩ := selOf_eq_some hf
          obtain ⟨k, ls', x, rfl, rfl⟩ := dcOf_eq_some hg
          simp [decoderUnits]

theorem wrapUnits_comp' (f g : CExpr S) :
    unitsOf (.comp f g) =
      match ocKOf g with
      | some k => if isLegChain f && ocLegOf g then [(k, chainFlags f, ocFlagsOf g)] else unitsOf f ++ unitsOf g
      | none => unitsOf f ++ unitsOf g := by
  unfold unitsOf
  rcases g with _ | _ | _ | _ | _ | _ | _ | ⟨g1, g2⟩ | _ <;> try (simp [wrapUnits, ocKOf]; done)
  rcases g1 with k | _ | _ | _ | _ | _ | _ | _ | _ <;> try (simp [wrapUnits, ocKOf]; done)
  simp only [ocKOf, ocLegOf, ocFlagsOf]
  by_cases hc : (isLegChain f && isLegChain g2) = true
  · rw [wrapUnits]; simp [hc]
  · rw [wrapUnits]; simp only [hc, Bool.false_eq_true, ↓reduceIte]; simp

theorem combComp_spec (f g : CExpr S) :
    (combComp (usumOf f) (usumOf g)).1 = usumOf (.comp f g) := by
  have hd := decoderUnits_comp' f g
  simp only [combComp, usumOf, USum.plain, USum.mk.injEq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · cases f <;> rfl
  · cases f <;> rfl
  · cases f <;> rfl
  · cases f <;> cases g <;> try rfl
    all_goals rename_i a b; cases a <;> rfl
  · exact hd.symm

theorem combComp_units (f g : CExpr S) :
    unitsOf f ++ unitsOf g ++ (combComp (usumOf f) (usumOf g)).2 = unitsOf (.comp f g) := by
  rw [wrapUnits_comp']
  simp only [combComp, usumOf]
  cases hg : ocKOf g with
  | none => simp
  | some k =>
      simp only
      by_cases hc : (isLegChain f && ocLegOf g) = true
      · simp only [hc, ↓reduceIte]
        obtain ⟨k', g', rfl, rfl⟩ := ocKOf_eq_some hg
        simp only [Bool.and_eq_true, ocLegOf] at hc
        have hf : unitsOf f = [] := by simp [unitsOf, wrapUnits_legChain hc.1]
        have hgu : unitsOf (.comp (.occ k') g') = [] := by
          rw [wrapUnits_comp']
          cases ocKOf g' <;> simp [isLegChain, unitsOf, wrapUnits, wrapUnits_legChain hc.2]
        rw [hf, hgu]
        rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem combTens_spec (f g : CExpr S) : combTens (usumOf f) (usumOf g) = usumOf (.tensor f g) := by
  simp only [combTens, usumOf, USum.plain, USum.mk.injEq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · cases f <;> rfl
  · simp [decoderUnits]

theorem foldl_unitStep_letters (σ : List USum) (U : List UUnit) (s : USum) :
    ∀ (ls : List (Fin n)) (m : List Bool),
      (ls.map CExpr.letterTok).foldl unitStep ({ s with sel := some m } :: σ, U) =
        ({ s with sel := some (List.replicate ls.length false ++ m) } :: σ, U)
  | [], m => by simp
  | a :: ls, m => by
      rw [List.map_cons, List.foldl_cons]
      have : unitStep ({ s with sel := some m } :: σ, U) (CExpr.letterTok a) =
          ({ s with sel := some (false :: m) } :: σ, U) := by
        simp [unitStep, CExpr.letterTok]
      rw [this, foldl_unitStep_letters σ U s ls (false :: m)]
      simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]

/-- **The pass over the tokens of an expression** pushes its summary and writes its local tensors. -/
theorem foldl_unitStep_tokens : ∀ (c : CExpr S) (σ : List USum) (U : List UUnit),
    c.tokens.foldl unitStep (σ, U) = (usumOf c :: σ, U ++ unitsOf c)
  | .occ k, σ, U => by
      simp [CExpr.tokens, unitStep, usumOf, USum.plain, unitsOf, wrapUnits, isLegChain, legPiece, isReadLeg,
        chainFlags, occKOf, ocKOf, ocLegOf, ocFlagsOf, selOf, tselOf, dcOf, decoderUnits]
  | .read a, σ, U => by
      simp [CExpr.tokens, unitStep, usumOf, USum.plain, unitsOf, wrapUnits, isLegChain, legPiece, isReadLeg,
        chainFlags, occKOf, ocKOf, ocLegOf, ocFlagsOf, selOf, tselOf, dcOf, decoderUnits]
  | .table l a b, σ, U => by
      simp [CExpr.tokens, unitStep, usumOf, USum.plain, unitsOf, wrapUnits, isLegChain, legPiece, isReadLeg,
        chainFlags, occKOf, ocKOf, ocLegOf, ocFlagsOf, selOf, tselOf, dcOf, decoderUnits]
  | .identity w, σ, U => by
      simp [CExpr.tokens, unitStep, usumOf, USum.plain, unitsOf, wrapUnits, isLegChain, legPiece, isReadLeg,
        chainFlags, occKOf, ocKOf, ocLegOf, ocFlagsOf, selOf, tselOf, dcOf, decoderUnits, idTok]
  | .cup w, σ, U => by
      simp [CExpr.tokens, unitStep, usumOf, USum.plain, unitsOf, wrapUnits, isLegChain, legPiece, isReadLeg,
        chainFlags, occKOf, ocKOf, ocLegOf, ocFlagsOf, selOf, tselOf, dcOf, decoderUnits, cupTok]
  | .cap w, σ, U => by
      simp [CExpr.tokens, unitStep, usumOf, USum.plain, unitsOf, wrapUnits, isLegChain, legPiece, isReadLeg,
        chainFlags, occKOf, ocKOf, ocLegOf, ocFlagsOf, selOf, tselOf, dcOf, decoderUnits, capTok]
  | .select ls, σ, U => by
      simp only [CExpr.tokens, List.foldl_cons]
      have h0 : unitStep (σ, U) (6, 0, (0, false), (0, false)) =
          ({ USum.plain with piece := true, read := true, sel := some [] } :: σ, U) := by simp [unitStep]
      rw [h0]
      have := foldl_unitStep_letters σ U { USum.plain with piece := true, read := true } ls []
      simp only at this
      rw [this]
      simp [usumOf, USum.plain, unitsOf, wrapUnits, isLegChain, legPiece, isReadLeg, chainFlags, occKOf, ocKOf,
        ocLegOf, ocFlagsOf, selOf, tselOf, dcOf, decoderUnits]
  | .comp f g, σ, U => by
      simp only [CExpr.tokens, List.foldl_append, foldl_unitStep_tokens f, foldl_unitStep_tokens g, List.foldl_cons,
        List.foldl_nil]
      have : unitStep (usumOf g :: usumOf f :: σ, U ++ unitsOf f ++ unitsOf g) compTok =
          ((combComp (usumOf f) (usumOf g)).1 :: σ, U ++ unitsOf f ++ unitsOf g ++ (combComp (usumOf f) (usumOf g)).2) := by
        simp [unitStep, compTok]
      rw [this, combComp_spec, List.append_assoc, List.append_assoc, ← List.append_assoc (unitsOf f),
        combComp_units]
  | .tensor f g, σ, U => by
      simp only [CExpr.tokens, List.foldl_append, foldl_unitStep_tokens f, foldl_unitStep_tokens g, List.foldl_cons,
        List.foldl_nil]
      have : unitStep (usumOf g :: usumOf f :: σ, U ++ unitsOf f ++ unitsOf g) tensTok =
          (combTens (usumOf f) (usumOf g) :: σ, U ++ unitsOf f ++ unitsOf g) := by
        simp [unitStep, tensTok]
      rw [this, combTens_spec]
      simp [unitsOf, wrapUnits]

end SymPlGH.Paper.Section14Record
