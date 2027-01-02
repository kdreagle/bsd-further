/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CostProfile
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Exhaust

/-!
# Shrinking packet graphs
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Topology

variable {ι : Type} {G : QGroup} {a : ℕ}

namespace Edges

def shrink (B : Edges ι Packet) (n : ℕ) : Edges ι Packet :=
  B.map (fun p => p.shrink n) (Packet.shrink_zero n) (fun p => (p.star_shrink n).symm)

@[simp] lemma shrink_apply (B : Edges ι Packet) (n : ℕ) (i j : ι) :
    B.shrink n i j = (B i j).shrink n := rfl

@[simp] lemma shrink_add (A B : Edges ι Packet) (n : ℕ) :
    (A + B).shrink n = A.shrink n + B.shrink n := by ext; simp

@[simp] lemma shrink_single (x y : ι) (p : Packet) (n : ℕ) :
    (single x y p).shrink n = single x y (p.shrink n) := by
  ext
  simp only [shrink_apply, single_apply, Packet.star_shrink]
  split_ifs <;> simp

end Edges

namespace Sky

class ShrinkLaw (S : Sky G a) : Prop where
  raw_shrink {ι : Type} [Finite ι] (B : Edges ι Packet) (w : ι → ℝ)
    : Tendsto (fun n => S.raw ((B.shrink n).profile G) w) atTop (𝓝 (S.raw (B.profile G) w))

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
