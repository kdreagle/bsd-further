/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LineStrict
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs

/-!
# Lines, saturation and degrees

Twisting by a common line (not necessarily invertible) preserves
rational cuts, and preserves poles of rational maps.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Line
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A L : W.C.Ob} {X : W.G.Cut} (l : W.Line L)
include l

theorem reg (x : W.Reg A X) : W.Reg (L * A) X := by
  simpa only [l.eta, full_one, one_mul] using l.bundle.reg_full.mul x

theorem sat_mul (x : W.Reg A X) : W.sat (L * A) X = L.full * W.sat A X := by
  simpa only [l.eta, full_one, one_mul] using x.sat_full_mul l.bundle

theorem deg_mul (x : W.Reg A X) : W.deg (L * A) X = W.deg A X + W.d L * len X := by
  simpa only [l.eta, full_one, one_mul, l.r] using x.deg_full_mul l.bundle

theorem pre_mul (x : W.Reg A X) : W.pre (L * A) X = L * W.pre A X := by
  rw [Coh.pre, Coh.pre, l.sat_mul x, l.mul_sub x.sat_le]

theorem post_mul (x : W.Reg A X) : W.post (L * A) X = L * W.post A X := by
  rw [Coh.post, Coh.post, l.sat_mul x, l.mul_quot x.sat_le]

end OAI.NumberTheory.BSD.RADCOM.Coh.Line
