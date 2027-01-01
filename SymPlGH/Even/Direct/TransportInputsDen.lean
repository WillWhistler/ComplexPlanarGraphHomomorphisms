module

public import SymPlGH.Even.Direct.InputsReader
public import SymPlGH.Even.Direct.Elim.ElimFollow
public import SymPlGH.Even.Direct.LiftSelTypedP
public import SymPlGH.Even.Direct.Lifted.LiftedElimRouteTD
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeAtoms
public import SymPlGH.Even.Direct.LetterFitNodes
public import SymPlGH.Even.Direct.Route.RouteCapDiag
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripProbePL

/-!
# The reader of the inputs reads the source of a transport

Lemma 14.34 (the decorated input words of the transports), at the typed
datum of Lemmas 13.25 and 14.37. The source segments of a transport under their members, typed at
the running lifts of their letters from a lift (`SegsTyped`), are typed there as a term (`typedSelLM_segSel`), so the
typed value of the source read from that lift is the source read by the members (`den_typedSelZ_segSel`). The reader
of the inputs reads a transport from the left lift of the input of its table, which is the left lift of the word of
its source; so its value is the source side of the coupon read at the lift, and untyped it has the letters and the
positions of that side (`transportValue_typedInputReader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **Segments typed at the running lifts of their letters are typed as a term** (Lemma 14.37), when no
segment has an empty word. -/
theorem typedSelLM_segSel (ev : AccTerm → 𝕄) :
    ∀ (segs : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (l0 : H),
      (∀ s ∈ segs, decoWordAt P s.1 s.2.1 ≠ []) →
      SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms →
      TypedSelLM hτ st pv P (lo := lo) (segSel (R := R₀) segs (ms.map ev))
        (runLifts l0 ((decoSelLetters lo P (segSel (R := R₀) segs (ms.map ev))).map T.σ))
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | s :: l, m :: ms, l0, hne, ⟨h1, h2⟩ => by
      have hx : ((decoWordAt P s.1 s.2.1).map Prod.fst).map lo ≠ [] := by
        simpa using hne s List.mem_cons_self
      show TypedSelLM hτ st pv P (lo := lo) (.cat (.ref s.1 (ev m) s.2.1) (segSel (R := R₀) l (ms.map ev)))
        (runLifts l0 ((((decoWordAt P s.1 s.2.1).map Prod.fst).map lo ++
          decoSelLetters lo P (segSel (R := R₀) l (ms.map ev))).map T.σ))
      rw [List.map_append, runLifts_append]
      refine ⟨?_, ?_⟩
      · obtain ⟨a, w, hw⟩ := List.exists_cons_of_ne_nil hx
        show TypesPort T lo st (fun h => (pv h).right) P (s.1, s.2.1) (((runLifts l0
          ((((decoWordAt P s.1 s.2.1).map Prod.fst).map lo).map T.σ)) ++ _).headD 1 * (ev m).right)
        rw [hw]
        exact h1
      · show TypedSelLM hτ st pv P (lo := lo) (segSel (R := R₀) l (ms.map ev))
          ((runLifts l0 ((((decoWordAt P s.1 s.2.1).map Prod.fst).map lo).map T.σ) ++ _).drop
            (((decoWordAt P s.1 s.2.1).map Prod.fst).map lo).length)
        rw [List.drop_left' (by rw [length_runLifts, List.length_map])]
        have e : ((𝓡).after l0 (((decoWordAt P s.1 s.2.1).map Prod.fst).map lo) : H) =
            listPerm ((((decoWordAt P s.1 s.2.1).map Prod.fst).map lo).map T.σ) * l0 := by
          rw [after_tdMemberReading hτ pv, EvenProg.wordPerm_eq_listPerm]
        rw [← e]
        exact typedSelLM_segSel ev l ms _ (fun s' hs' => hne s' (List.mem_cons_of_mem _ hs')) h2

/-- **The source of a transport typed from a lift is read by the members from it**
(Lemmas 13.25, 14.34 and 14.37): the typed value of the segments under their members, read from the
lift at the typed reading. -/
theorem den_typedSelZ_segSel [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (ev : AccTerm → 𝕄)
    (segs : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (l0 : H) (hne : ∀ s ∈ segs, decoWordAt P s.1 s.2.1 ≠ [])
    (hty : SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev l0 segs ms) :
    DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T lo hreaders P (((segSel (R := R₀) segs ms).map ev).map fun x => x.left) l0) =
      (𝓡).den P l0 ((segSel (R := R₀) segs ms).map ev) := by
  have h := den_typedSelL_eq_den T lo tl loT hτ pv D₀ untyped hcount P κ st I _ _ l0 (noDupRef_segSel segs (ms.map ev))
    (typedSelLM_segSel T lo tl loT hτ pv D₀ untyped hcount P κ st ev segs ms l0 hne hty)
    (fun i hi => getD_runLifts_map T.σ _ l0 i hi)
  rw [← typedSelZ_eq_typedSelL_runLifts hτ P _ l0 rfl, ← segSel_map] at h
  exact h
/-- The letters of an explicit word read by the members, untyped, are its letters. -/
theorem untyped_readLits (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) :
    ∀ (l : H) (s : SelWord R₀), (SelWord.letters ((𝓡).readLits l s)).map untyped = s.map Sigma.fst
  | _, [] => rfl
  | l, a :: s => by
      show untyped (T.lo l a.1) :: (SelWord.letters ((𝓡).readLits (T.σ a.1 * l) s)).map untyped =
        a.1 :: s.map Sigma.fst
      rw [I.untyped_lo, untyped_readLits I (T.σ a.1 * l) s]

/-- The letters of a word read by the members, untyped, are the letters of the word. -/
theorem untyped_readWord (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (x : 𝕄) :
    ∀ (l : H) (w : DecoWord), (SelWord.letters ((𝓡).readWord l x w)).map untyped = (w.map Prod.fst).map lo
  | _, [] => rfl
  | l, t :: w => by
      show untyped (loT (tl t.1 l)) :: (SelWord.letters ((𝓡).readWord (T.σ (lo t.1) * l) x w)).map untyped =
        lo t.1 :: (w.map Prod.fst).map lo
      rw [I.lo_tl, I.untyped_lo, untyped_readWord I x (T.σ (lo t.1) * l) w]

/-- **The letters of a term read by the members, untyped, are its letters**, without repeated references. -/
theorem untyped_letters_den (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) :
    ∀ (l : H) (σ : DecoSel R₀ 𝕄), EvenProg.NoDupRef σ →
      (SelWord.letters ((𝓡).den P l σ)).map untyped = decoSelLetters lo P σ
  | l, .lit s, _ => untyped_readLits T lo tl loT hτ pv D₀ untyped hcount P κ st I l s
  | l, .ref j x b, _ => untyped_readWord T lo tl loT hτ pv D₀ untyped hcount P κ st I x l (decoWordAt P j b)
  | l, .cat x y, hnd => by
      show (SelWord.letters ((𝓡).den P l x ++ (𝓡).den P _ y)).map untyped = decoSelLetters lo P x ++ _
      simp only [SelWord.letters, List.map_append] at *
      erw [untyped_letters_den I l x hnd.1, untyped_letters_den I _ y hnd.2]
  | _, .dupRef _ _ _ _, hnd => absurd hnd (by simp [EvenProg.NoDupRef])

variable (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (hun : ∀ x, RT.readerCount x = R₀.readerCount (untyped x))

/-- **The reader of the inputs reads the source of a transport as the coupon reads it**
(Lemmas 13.25, 14.34 and 14.37): read from the left lift of the input of the table, which is the
left lift of the word of its source
(`hin`, `hout`), the typed value of the source segments under their members is the source side of the coupon read at
its lift; untyped it has the letters of the side and the positions of the side. -/
theorem transportValue_typedInputReader [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hX : X.letterOf = lo) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
    (hPW : ∀ a, (segDecoWord P (segs a)).map Prod.fst = ws.word a) (ev : AccTerm → 𝕄) (ρ : H) (l a b : ℕ)
    (ms : List AccTerm) (hl : ms.length = (segs a).length) (hne : ∀ s ∈ segs a, decoWordAt P s.1 s.2.1 ≠ [])
    (hty : SegsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev (permLift (outP (.identity (a, false))) ρ)
      (segs a) ms) :
    TSel.letters (untypeSel R₀.readerCount untyped hun (typedInputReader T lo hreaders P (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) inProgram 𝓡 (fun x => x.left) ρ
        (.table l (a, false) (b, false)) ((segSel (segs a) ms).map ev))) = sideLetters X ws [(a, false)] ∧
    ∀ k, (untypeSel R₀.readerCount untyped hun (typedInputReader T lo hreaders P (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) inProgram 𝓡 (fun x => x.left) ρ
        (.table l (a, false) (b, false)) ((segSel (segs a) ms).map ev))).pos k =
      RT.posOf (sideDenL 𝓡 P outP (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) segs ρ
        [(a, false)] ms ev) k := by
  have hio : inProgram (.table l (a, false) (b, false)) = outP (.identity (a, false)) := by
    rw [hin, hout]
    rfl
  have hval : typedInputReader T lo hreaders P (typedDecoProgram T lo tl P)
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) inProgram 𝓡 (fun x => x.left) ρ
      (.table l (a, false) (b, false)) ((segSel (segs a) ms).map ev) =
      sideDenL 𝓡 P outP (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) segs ρ
        [(a, false)] ms ev := by
    rw [sideDenL_single (outP := outP) (segs := segs) (mr := 𝓡) (P := P)
      (pl := fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) (ev := ev) ρ (a, false) ms
      (by simpa [portSegsAt] using hl)]
    show DecoSel.den _ _ (typedSelZ T lo hreaders P _ (permLift (inProgram _) ρ)) = _
    rw [hio]
    exact den_typedSelZ_segSel T lo tl loT hτ pv D₀ untyped hcount P κ st I ev (segs a) ms _ hne hty
  rw [hval]
  refine ⟨?_, fun k => by rw [pos_untypeSel]⟩
  rw [letters_untypeSel, sideDenL_single (outP := outP) (segs := segs) (mr := 𝓡) (P := P)
    (pl := fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) (ev := ev) ρ (a, false) ms
    (by simpa [portSegsAt] using hl)]
  have hnd := noDupRef_segSel (R := R₀) (portSegsAt segs id (a, false)) (ms.map ev)
  rw [← segSel_map] at hnd
  have hdl := decoSelLetters_segSel lo P (portSegsAt segs id (a, false)) (ms.map ev)
    (by simpa [portSegsAt] using hl.symm)
  rw [← segSel_map] at hdl
  refine (untyped_letters_den T lo tl loT hτ pv D₀ untyped hcount P κ st I _ _ hnd).trans ?_
  rw [hdl]
  simp only [sideLetters, List.flatMap_cons, List.flatMap_nil, List.append_nil, portWordAt, Bool.false_eq_true,
    ↓reduceIte, portSegsAt, ← hPW a, hX, List.map_map]
  rfl

end TD

end SymPlGH.Record.Direct
