module

public import SymPlGH.Paper.Section14PlusRotRegroupPorts

/-!
# The local tensors of the sides and the seams with their legs (proof of Lemma 14.36, with Lemma 14.43)

A local tensor of a side or a seam with its legs (`PlusCatalogue.wrapOcc`) is its coupon between the readers and
identities of its legs. With identities on all legs (an adjoint of an inclusion), or a reader on the first leg of its
source of one letter and identities elsewhere (an inclusion), it is right-linear and commutes with the left action
where its coupon does (`adjPiece_ok`, `inclPiece_ok`), under the reader laws. An expression between two words of the
same permutation keeps the permutation of its words (`UTc.of_words_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {d : ℕ} {Dt : PTData P.R.signature d}

/-- **An expression between two words of the same permutation keeps the permutation of its words.** -/
theorem UTc.of_words_perm {c : CExpr P.R.signature} {U V : List (Fin P.R.letters)}
    (h : Words P.X (Cat.plusProgram ws) c U V) (hp : wordPerm Dt.σ U = wordPerm Dt.σ V) :
    UTc Dt P.X (Cat.plusProgram ws) c := by
  intro u v x p hx
  obtain ⟨rfl, rfl⟩ := h u v x p hx
  exact hp

/-- **The legs of a word with identities on its legs are a unit** on its letters. -/
theorem unitOn_readsAt_id (lg : ℕ → Letter → CExpr P.R.signature) :
    ∀ (off : ℕ) (w : Word), (∀ o a, off ≤ o → lg o a = .identity (Cat.leafAddr ws a, false)) → Cat.Listed w →
      UnitOn Dt P.X (Cat.plusProgram ws) (Cat.readsAt ws lg off w) (lw w)
  | off, [], _, _ => by
      have h := unitOn_identity (Dt := Dt) Cat ws (Cat.emptyAddr ws, false)
      rw [word_emptyPort] at h
      exact h
  | off, a :: w, hid, hw => by
      have ha : a ∈ Cat.letters := hw a List.mem_cons_self
      have h1 := unitOn_identity (Dt := Dt) Cat ws (Cat.leafAddr ws a, false)
      have e : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] := by
        simp [portWordAt, PlusCatalogue.word_leafAddr Cat ws a ha]
      rw [e] at h1
      have h2 := unitOn_readsAt_id lg (off + 1) w (fun o b ho => hid o b (by omega))
        (fun b hb => hw b (List.mem_cons_of_mem a hb))
      have h3 := h1.tensor h2
      simp only [PlusCatalogue.readsAt, hid off a le_rfl]
      simpa using h3

/-- **A local tensor with identities on all its legs** (an adjoint of an inclusion), with one key, is right-linear and
commutes with the left action where its coupon does. -/
theorem adjPiece_ok (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)) (lg : ℕ → Letter → CExpr P.R.signature)
    (hid : ∀ o a, lg o a = .identity (Cat.leafAddr ws a, false)) (k : Fin P.R.signature.coupons) (u v : Word)
    (hu : Cat.Listed u) (hv : Cat.Listed v) (κ : PlusVarKey)
    (hRL : RLc Dt P.X (Cat.plusProgram ws) (.occ k) [κ]) (hLC : LCc Dt P.X (Cat.plusProgram ws) (.occ k) [κ]) :
    RLc Dt P.X (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) [κ] ∧
      LCc Dt P.X (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) [κ] := by
  have U0 := unitOn_readsAt_id (Dt := Dt) lg 0 u (fun o a _ => hid o a) hu
  have U1 := unitOn_readsAt_id (Dt := Dt) lg u.length v (fun o a _ => hid o a) hv
  have kocc : KOk P.X (Cat.plusProgram ws) (.occ k) [κ] := kOk_of_count rfl
  have _ := hP
  refine ⟨?_, ?_⟩
  · exact RLc.of_eq (RLc.comp (rLc_nil _) (RLc.comp hRL (rLc_nil _) kocc) U0.kOk) (by simp)
  · exact LCc.of_eq (LCc.comp U0.lcc (LCc.comp hLC U1.lcc kocc) U0.kOk) (by simp)

/-- **A local tensor with a reader on the first leg of its source of one letter and identities elsewhere** (an
inclusion), with two keys, is right-linear and commutes with the left action where its coupon does, under the reader
laws. -/
theorem inclPiece_ok (hB : Dt.ReaderLaws) (lg : ℕ → Letter → CExpr P.R.signature)
    (h0 : ∀ a, lg 0 a = .read (P.X.letterOf a)) (hid : ∀ o a, 1 ≤ o → lg o a = .identity (Cat.leafAddr ws a, false))
    (k : Fin P.R.signature.coupons) (x : Letter) (v : Word) (hv : Cat.Listed v) (κr κo : PlusVarKey)
    (hRL : RLc Dt P.X (Cat.plusProgram ws) (.occ k) [κo]) (hLC : LCc Dt P.X (Cat.plusProgram ws) (.occ k) [κo]) :
    RLc Dt P.X (Cat.plusProgram ws) (Cat.wrapOcc ws lg k [x] v) [κr, κo] ∧
      LCc Dt P.X (Cat.plusProgram ws) (Cat.wrapOcc ws lg k [x] v) [κr, κo] := by
  have U0 := unitOn_readsAt_id (Dt := Dt) lg 1 [] hid (by simp)
  have U1 := unitOn_readsAt_id (Dt := Dt) lg 1 v hid hv
  have kocc : KOk P.X (Cat.plusProgram ws) (.occ k) [κo] := kOk_of_count rfl
  have krd : KOk P.X (Cat.plusProgram ws) (.read (P.X.letterOf x)) [κr] := kOk_of_count rfl
  have e : Cat.wrapOcc ws lg k [x] v = .comp (.tensor (.read (P.X.letterOf x)) (Cat.readsAt ws lg 1 []))
      (.comp (.occ k) (Cat.readsAt ws lg 1 v)) := by
    simp only [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, h0, List.length_singleton]
  rw [e]
  refine ⟨?_, ?_⟩
  · exact RLc.of_eq (RLc.comp (RLc.tensor hB.passLeft (rLc_read hB _ κr) (rLc_nil _) krd)
      (RLc.comp hRL (rLc_nil _) kocc) (krd.tensor U0.kOk)) (by simp)
  · exact LCc.of_eq (LCc.comp (LCc.tensor hB.passLeft (lCc_read hB _ κr) U0.lcc U0.utc krd)
      (LCc.comp hLC U1.lcc kocc) (krd.tensor U0.kOk)) (by simp)

end SymPlGH.Paper.Section14Composite
