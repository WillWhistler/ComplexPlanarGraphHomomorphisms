module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLabP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafValP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripValP

/-!
# The values of the decorations of the copies as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of the decoration of the letter `k` of the copy of the island entry at an offset (`Record.privIslVal`) is
read off the word node of the offset: at a strip the value of the strip, at a leaf the value of the chain of the letter
read off the leaves of the evaluation expression with their regions (`leafChainValP`), `1` elsewhere. So it is a
program (`privIslValP`, `privIslValP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB ifProgram ifProgram_run andP andP_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run notP notP_run inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature)
  {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterXP : Program (ℕ × Bool) ℕ PB NB) (letterX_run : ∀ x, letterXP.run x = (X.letterOf x).val)
  {Z : Type} {eZ : BitEncoding Z} (slLP dlLP : Program ℕ Bool NB BB)
  (tokP : Program Z (List CToken) eZ (listBitEncoding ctokenBits)) (sx : Program Z SCtx eZ sCtxB)
  (vl : Program Z (List ((ℕ × ℕ) × ℕ)) eZ (listBitEncoding (prodBitEncoding NNB NB)))
  (cxV : Program Z (VCtx G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ
    (vctxB G (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
  (svP : Program Z (RT.Perms ⋊[actHom hτ.act hτ.mul] G) eZ (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
  (offP kP : Program Z ℕ eZ NB)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The value of the decoration of the letter `k` of the copy of the island entry at an offset**
(`Record.privIslVal`), as a program, from the value `svP` of the letter of a strip. -/
def privIslValP : Program Z VG eZ (valB VG) :=
  let x : Program ((ℕ × ℕ × CToken) × Z) (ℕ × ℕ × CToken) _ wTB := entProgram wTB
  let t : Program ((ℕ × ℕ × CToken) × Z) CToken _ ctokenBits := (projectSecond NB _).comp ((projectSecond NB _).comp x)
  let o : Program ((ℕ × ℕ × CToken) × Z) ℕ _ NB := (projectFirst NB _).comp ((projectSecond NB _).comp x)
  let lab : Program ((ℕ × ℕ × CToken) × Z) ℕ _ NB := (projectFirst NB _).comp ((projectSecond NB _).comp t)
  let s : Program ((ℕ × ℕ × CToken) × Z) (ℕ × Bool) _ PB :=
    (projectFirst PB PB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp t))
  let tag2 := isNatProgram ((projectFirst NB _).comp t) 2
  let dt : Program ((ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ × CToken) × Z)) _ _ LDB := entProgram LDB
  let leafV : Program ((ℕ × ℕ × CToken) × Z) VG _ (valB VG) :=
    ifProgram (andP tag2 (andP (notP (slLP.comp lab)) (dlLP.comp lab)))
      (optCase (islLeafDataP (inProgram sx) (inProgram vl) o s (inProgram kP)) (0, (0, 0), (0, 0))
        ((leafChainValP hτ X letterXP letterX_run).comp
          (((((inProgram o).fanout (inProgram (inProgram kP)))).fanout dt).fanout (inProgram (inProgram cxV))))
        (constant _ (valB VG) 1))
      (constant _ (valB VG) 1)
  optCase (findP (wordToksP tokP) (eqNatV ((projectFirst NB _).comp x) (inProgram offP)) (0, 0, (0, 0, (0, false), (0, false))))
    (0, 0, (0, 0, (0, false), (0, false)))
    (ifProgram (andP tag2 (slLP.comp lab)) (inProgram svP) leafV)
    (constant _ (valB VG) 1)

/-- **The program prints the value of the decoration of a letter of a copy**, when its parts print the tokens of the
evaluation expression, the context of its step test, the letters of its readers, its leaves with their regions and the
value of the letter of a strip. -/
theorem privIslValP_run (z : Z) (r : Record) (y : List (Fin d)) (startVal : ℕ → VG)
    (htok : tokP.run z = (Record.evalWith Cat Ev K starts r).2.tokens)
    (hsx : sx.run z = sctxOf (Record.evalProgram Cat Ev K r) (Record.evalWith Cat Ev K starts r).2)
    (hvl : vl.run z = varLetters (Record.evalWith Cat Ev K starts r).2 0 0)
    (hcx : cxV.run z = (((emitT hτ code (inPC TL X (Record.evalProgram Cat Ev K r))
        (outPC TL X (Record.evalProgram Cat Ev K r)) y 1 0 0 none 1 0 (Record.evalWith Cat Ev K starts r).2,
      emitT hτ code (inPC TL X (Record.evalProgram Cat Ev K r)) (outPC TL X (Record.evalProgram Cat Ev K r))
        (y.drop (nVars (Record.evalWith Cat Ev K starts r).2)) 1 0 0 none 1 0 (Record.evalWith Cat Ev K starts r).2),
      (nComps (Record.evalWith Cat Ev K starts r).2, wordLens (Record.evalProgram Cat Ev K r))),
      (Record.evalProgram Cat Ev K r, (wordLens (Record.evalProgram Cat Ev K r),
        wordPermTable TL X (Record.evalProgram Cat Ev K r)))))
    (hsv : svP.run z = Record.privStripVal Cat Ev wl K starts slLP.run TL hτ code r y startVal (offP.run z) (kP.run z)) :
    (privIslValP X TL hτ letterXP letterX_run slLP dlLP tokP sx vl cxV svP offP kP).run z =
      Record.privIslVal Cat Ev wl K starts X slLP.run dlLP.run TL hτ code r y startVal (offP.run z) (kP.run z) := by
  have hf : (wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0).find? (fun x => decide (x.1 = offP.run z)) =
      ((wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).find? fun e => e.1 == offP.run z).map
        fun e => (e.1, e.2.1, nodeTok e.2.2) := by
    rw [wordToksFrom_tokens, List.find?_map]
    congr 1
  unfold privIslValP Record.privIslVal
  rw [optCase_run, findP_run, wordToksP_run, htok]
  rw [show ((wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0).find? fun a =>
      (eqNatV ((projectFirst NB _).comp (entProgram wTB)) (inProgram offP)).run (a, z)) =
      (wordToksFrom (Record.evalWith Cat Ev K starts r).2.tokens 0 0).find? (fun x => decide (x.1 = offP.run z)) from by
    congr 1]
  rw [hf]
  cases hfe : (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).find? (fun e => e.1 == offP.run z) with
  | none => simp [constant_run]
  | some e =>
      have he := List.mem_of_find?_eq_some hfe
      obtain ⟨e1, o, J⟩ := e
      simp only [Option.map_some]
      rcases isWord_of_mem_wordNodes _ 0 0 _ he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
        simp only at hJ <;> subst hJ
      · simp only [nodeTok, CExpr.tokens, List.headD_cons, ifProgram_run, andP_run, isNatProgram_run, Program.comp_run,
          projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, hsv, islStripB, islWalk, notP_run,
          decide_true, Bool.true_and]
        by_cases hs : slLP.run l = true
        · simp [hs]
        · have hs' : slLP.run l = false := by simpa using hs
          by_cases hd : dlLP.run l = true
          · simp only [hs', hd, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true, and_self,
              optCase_run, islLeafDataP_run (inProgram sx) (inProgram vl) _ _ _ _ _ (_, z) (by simpa using hsx)
                (by simpa using hvl), islLeafChain_eq]
            simp only [Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run]
            cases islLeafData (Record.evalProgram Cat Ev K r) (Record.evalWith Cat Ev K starts r).2 o s (kP.run z) with
            | none => simp [constant_run]
            | some dt =>
                simp only [Option.map_some, Option.getD_some, Program.fanout_run, Program.comp_run, inProgram_run,
                  entProgram_run, projectFirst_run, projectSecond_run, hcx]
                rw [leafChainValP_run, leafChainValC_eq]
          · have hd' : dlLP.run l = false := by simpa using hd
            simp [hs', hd', constant_run]
      all_goals simp [nodeTok, CExpr.tokens, ifProgram_run, andP_run, isNatProgram_run, islStripB, islWalk, constant_run]

end SymPlGH.Paper.Section14Record
