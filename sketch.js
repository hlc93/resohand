let handPose;
let video;
let hands = [];
let particles = [];
let fireflies = [];
let isPerformanceEnded = false;
let performanceChordHistory = [];
let performanceDegreeCounts = Array(7).fill(0);
let lastRecordedChordKey = "";
let endingGestureFrames = 0;
let performanceStartedAt = 0;
let performanceSequence = 0;
let artworkGraphic = null;
let artworkSeed = 0;
let liveWaveActivity = 0;
let canvasRecorder = null;
let canvasRecordingStream = null;
let canvasRecordingAudioDestination = null;
let canvasRecordingChunks = [];
let canvasRecordingFailed = false;
let canvasRecordingFinalizing = false;
let canvasRecordingStartedAt = 0;
let webmDurationFixPromise = null;
const ENDING_GESTURE_HOLD_FRAMES = 120;

let oscNodes = [];
let gainNodes = [];
let masterGain = null;
let masterFilter = null;
let limiter = null;
let bassFilter = null;
let masterReverb = null;
let arpeggioReverbSend = null;
let isAudioStarted = false;
let lastActiveMasterGain = 0;
let modelLoaded = false;
let currentInstrument = "synth";
let playbackMode = "chord";
let arpeggioBpm = 120;
let nextArpeggioCycleAt = 0;
let arpeggioEvents = [];
let arpeggioVoicesActive = Array(6).fill(false);
let activeArpeggioNotes = [];
let pendingArpeggioNotes = null;
let arpeggioMeter = 4;
let arpeggioMeterCycleCount = 0;
const ARPEGGIO_BASE_BPM = 120;
const ARPEGGIO_BASE_NOTE_INTERVAL = 125;

const instrumentPresets = {
  synth: {
    type: "sine",
    partials: [],
    gain: 1,
    filterQ: 0.5
  },
  "electric-piano": {
    type: "custom",
    partials: [1, 0.55, 0.22, 0.08, 0.03],
    gain: 0.72,
    filterQ: 1.2
  },
  pad: {
    type: "custom",
    partials: [1, 0.55, 0.32, 0.2, 0.12, 0.08, 0.05],
    gain: 0.58,
    filterQ: 0.7
  },
  bell: {
    type: "custom",
    partials: [1, 0.05, 0.75, 0.03, 0.48, 0.02, 0.28],
    gain: 0.5,
    filterQ: 1.5
  }
};

const baseNotes = ["C", "C#", "D", "Eb", "E", "F", "F#", "G", "Ab", "A", "Bb", "B"];
let currentKeyIndex = 0;

const scaleDegreeOffsets = [
  [0, 4, 7],   // 1級 大三和弦 (C)
  [2, 5, 9],   // 2級 小三和弦 (Dm)
  [4, 7, 11],  // 3級 小三和弦 (Em)
  [5, 9, 12],  // 4級 大三和弦 (F)
  [7, 11, 14], // 5級 大三和弦 (G)
  [9, 12, 16], // 6級 小三和弦 (Am)
  [11, 14, 17] // 7級 減三和弦 (Bdim)
];

const chordRootOffsets = [0, 2, 4, 5, 7, 9, 11];
const chordQualities = ["", "m", "m", "", "", "m", "dim"];

const degreeColors = [
  [255, 195, 65],  // 1級：黃色
  [50, 205, 210],  // 2級：青藍綠
  [155, 225, 125], // 3級：淺綠
  [55, 100, 220],  // 4級：深藍
  [235, 65, 75],   // 5級：紅色
  [255, 135, 45],  // 6級：橘色
  [175, 95, 220]   // 7級：紫色
];
const ARTWORK_WAVE_CYCLES = [1.55, 1.72, 1.88, 2.02, 1.78, 1.62, 2.14];
const ARTWORK_WAVE_PHASES = [0.1, 0.55, 1.05, 1.55, 1.95, 2.4, 2.8];
let currentGlowColor = [...degreeColors[0]];
let currentWaveColor = [...degreeColors[0]];
let tutorialStepIndex = 0;
const TUTORIAL_STORAGE_KEY = "resohand-tutorial-completed";
const tutorialSteps = [
  {
    title: "開始演奏",
    body: "若瀏覽器詢問，請允許使用攝影機。\n關閉教學後，點擊畫面任意位置啟動聲音，雙手保持在鏡頭內。"
  },
  {
    title: "左手選擇和弦級數",
    body: "左手伸出 1–5 根手指選擇 I–V 級和弦。\n拇指加小指選 vi；拇指加食指選 vii°。"
  },
  {
    title: "右手控制和弦",
    body: "拇指加入低八度根音；食指加入屬七和弦；中指加入高八度根音。\n已彈出的音會延續到和弦改變並帶有殘響。"
  },
  {
    title: "音量與轉調",
    body: "右手高度調整音量。選單可更換音色與播放模式。\n拍號輔助設定琶音循環。可用滾輪或直接輸入 BPM。\n使用半音按鈕或鍵盤 ← / → 轉調；\n只伸出小指，再傾斜手掌並稍作停留，亦可轉調。"
  },
  {
    title: "結束並匯出",
    body: "雙手握拳維持 2 秒即可結束演奏，或按上方的「結束演奏」按鈕。\n完成後可匯出圖檔或開始新一段；也可錄製畫布並下載影片。"
  }
];

const HAND_COLORS = {
  left: [195, 135, 235],
  right: [245, 160, 80],
  bridge: [218, 174, 116]
};

// 左手級數防抖
let rawDegree = 0;
let stableDegree = 0;
let degreeHoldFrames = 0;
const LEFT_DEBOUNCE_THRESHOLD = 4;

// 右手屬性防抖
let rawChordType = "triad";
let stableChordType = "triad";
let chordTypeHoldFrames = 0;

let rawOctaveHigh = false;
let stableOctaveHigh = false;
let octaveHoldFrames = 0;

let rawBassRoot = false;
let stableBassRoot = false;
let bassRootHoldFrames = 0;

const RIGHT_DEBOUNCE_THRESHOLD = 10; 

let lastDegree = -1;
let lastChordType = "";
let lastOctaveState = false;
let lastBassRootState = false;

const slideSpeedTime = 0.11;
let trackedLeftWristX = null;
let trackedRightWristX = null;
let uiHideTimer = null;
let lastPointerY = null;
let rawTransposePinkyPose = false;
let stableTransposePinkyPose = false;
let transposePinkyHoldFrames = 0;
let transposeMissingFrames = 0;
let transposeHandDetected = false;
let transposeTiltOffset = null;
let transposeCandidateDirection = 0;
let showTransposeDebug = false;
let showCameraFeed = false;
let transposeNeutralTilt = null;
let smoothedTransposeTilt = null;
let transposeTiltDwellFrames = 0;
let transposeNeutralDwellFrames = 0;
let transposeTiltLatched = false;
let transposeTiltLatchedDirection = 0;
let transposeTiltNeutralCrossed = false;

const FADE_IN_TIME = 0.35;
const FADE_OUT_TIME = 0.45;
const UI_HIDE_DELAY = 1500;
const UI_REVEAL_ZONE = 110;
const UI_HIDE_START_RATIO = 0.72;
const TRANSPOSE_PINKY_DEBOUNCE_FRAMES = 10;
const TRANSPOSE_TRACKING_GRACE_FRAMES = 150;
const TRANSPOSE_TILT_SMOOTHING = 0.4;
const TRANSPOSE_TILT_THRESHOLD = 20;
const TRANSPOSE_TILT_RESET_THRESHOLD = 8;
const TRANSPOSE_TILT_DWELL_FRAMES = 8;
const TRANSPOSE_TILT_REVERSE_DWELL_FRAMES = 8;
const TRANSPOSE_TILT_RESET_FRAMES = 12;

function preload() {
  let options = {
    maxHands: 2,
    flipped: true
  };
  handPose = ml5.handPose(options);
}

function setup() {
  createCanvas(windowWidth, windowHeight);
  window.addEventListener("mousemove", handleUiMouseMove);
  window.addEventListener("keydown", handleTransposeShortcut);
  initializeTutorial();
  
  fill(22, 14, 10);
  rect(0, 0, width, height);

  try {
    video = createCapture(VIDEO);
    video.size(320, 240);
    video.hide();

    handPose.detectStart(video, results => {
      if (results) {
        hands = results;
        modelLoaded = true;
      }
    });
  } catch (e) {
    console.error("Camera / HandPose Init Error:", e);
  }

  initializeAudio();
}

function initializeTutorial() {
  updateTutorialStep();
  let hasCompletedTutorial = false;
  try {
    hasCompletedTutorial = localStorage.getItem(TUTORIAL_STORAGE_KEY) === "true";
  } catch (error) {
    console.warn("Tutorial completion state could not be read:", error);
  }
  if (!hasCompletedTutorial) openTutorial();
}

function openTutorial() {
  let overlay = document.getElementById("tutorial-overlay");
  if (!overlay) return;
  tutorialStepIndex = 0;
  updateTutorialStep();
  overlay.hidden = false;
  let closeButton = document.getElementById("tutorial-close");
  if (closeButton) closeButton.focus();
}

function closeTutorial() {
  let overlay = document.getElementById("tutorial-overlay");
  if (overlay) overlay.hidden = true;
  try {
    localStorage.setItem(TUTORIAL_STORAGE_KEY, "true");
  } catch (error) {
    console.warn("Tutorial completion state could not be saved:", error);
  }
}

function moveTutorialStep(direction) {
  tutorialStepIndex = constrain(tutorialStepIndex + direction, 0, tutorialSteps.length - 1);
  updateTutorialStep();
  let nextButton = document.getElementById("tutorial-next");
  if (nextButton) nextButton.focus();
}

function updateTutorialStep() {
  let step = tutorialSteps[tutorialStepIndex];
  if (!step) return;
  let title = document.getElementById("tutorial-step-title");
  let body = document.getElementById("tutorial-step-body");
  let counter = document.getElementById("tutorial-step-counter");
  let progressFill = document.getElementById("tutorial-progress-fill");
  let previousButton = document.getElementById("tutorial-previous");
  let nextButton = document.getElementById("tutorial-next");
  if (title) title.textContent = step.title;
  if (body) body.textContent = step.body;
  if (counter) counter.textContent = `${tutorialStepIndex + 1} / ${tutorialSteps.length}`;
  if (progressFill) {
    progressFill.style.width = `${(tutorialStepIndex + 1) / tutorialSteps.length * 100}%`;
  }
  if (previousButton) previousButton.disabled = tutorialStepIndex === 0;
  if (nextButton) {
    nextButton.textContent = tutorialStepIndex === tutorialSteps.length - 1 ? "完成" : "下一步";
  }
}

function advanceTutorial() {
  if (tutorialStepIndex === tutorialSteps.length - 1) {
    closeTutorial();
    return;
  }
  moveTutorialStep(1);
}

function handleUiMouseMove(event) {
  lastPointerY = event.clientY;
  let uiContainer = document.getElementById("ui-container");
  if (!uiContainer) return;

  if (lastPointerY <= UI_REVEAL_ZONE) {
    if (uiHideTimer !== null) {
      clearTimeout(uiHideTimer);
      uiHideTimer = null;
    }
    uiContainer.classList.remove("is-hidden");
    return;
  }

  if (lastPointerY >= height * UI_HIDE_START_RATIO) {
    if (!uiContainer.classList.contains("is-hidden") && uiHideTimer === null) {
      uiHideTimer = window.setTimeout(() => {
        uiHideTimer = null;
        if (lastPointerY >= height * UI_HIDE_START_RATIO) {
          uiContainer.classList.add("is-hidden");
        }
      }, UI_HIDE_DELAY);
    }
  } else if (uiHideTimer !== null) {
    clearTimeout(uiHideTimer);
    uiHideTimer = null;
  }
}

function initializeAudio() {
  if (oscNodes.length === 6 && masterGain) return;

  try {
    limiter = new Tone.Limiter(-1.5).toDestination();
    masterGain = new Tone.Gain(0).connect(limiter);
    masterReverb = new Tone.Reverb({ decay: 2.4, wet: 1 }).connect(masterGain);
    arpeggioReverbSend = new Tone.Gain(0).connect(masterReverb);
    masterFilter = new Tone.Filter(2200, "lowpass").connect(masterGain);
    bassFilter = new Tone.Filter(400, "lowpass").connect(masterGain);

    oscNodes = [];
    gainNodes = [];

    for (let i = 0; i < 6; i++) {
      let initialGain = (i === 0) ? 0.9 : 0;
      let targetDest = (i === 0) ? bassFilter : masterFilter;
      let g = new Tone.Gain(initialGain).connect(targetDest);
      g.connect(arpeggioReverbSend);
      let osc = new Tone.Oscillator({
        frequency: 261.63,
        type: "sine"
      }).connect(g);
      setOscillatorInstrument(osc, instrumentPresets[currentInstrument]);

      oscNodes.push(osc);
      gainNodes.push(g);
    }
  } catch (e) {
    console.error("Audio Nodes Init Error:", e);
  }
}

function setOscillatorInstrument(osc, preset) {
  if (preset.partials.length > 0) {
    osc.partials = preset.partials;
  } else {
    osc.type = preset.type;
  }
}

function windowResized() {
  resizeCanvas(windowWidth, windowHeight);
  if (isPerformanceEnded) {
    createPerformanceArtwork();
    drawPerformanceEndScreen();
    return;
  }
  fill(22, 14, 10);
  rect(0, 0, width, height);
}

async function mousePressed() {
  if (!isAudioStarted) {
    try {
      initializeAudio();
      await Tone.start();
      await Tone.context.resume();

      isAudioStarted = true;
      startNewPerformance();

      for (let osc of oscNodes) {
        if (osc) osc.start();
      }

      updateContinuousChordHz(true);
      
      if (masterGain && masterGain.gain) {
        masterGain.gain.setValueAtTime(0, Tone.now());
      }
    } catch (err) {
      console.error("Audio Start Error:", err);
    }
  }
}

function startNewPerformance() {
  isPerformanceEnded = false;
  liveWaveActivity = 0;
  performanceChordHistory = [];
  performanceDegreeCounts = Array(7).fill(0);
  lastRecordedChordKey = "";
  endingGestureFrames = 0;
  lastActiveMasterGain = 0;
  performanceStartedAt = Date.now();
  performanceSequence++;
  artworkSeed = 0;
  fireflies = [];
  if (artworkGraphic) {
    artworkGraphic.remove();
    artworkGraphic = null;
  }
  particles = [];
  updatePerformanceControls(false);
}

function startNextPerformance() {
  if (!isPerformanceEnded) return;
  startNewPerformance();
  if (playbackMode === "arpeggio") updateContinuousChordHz(true);
}

function draw() {
  if (isAudioStarted && Tone.context.state !== "running") {
    Tone.context.resume();
  }

  if (isPerformanceEnded) {
    drawPerformanceEndScreen();
    return;
  }

  drawAnimatedBackground();
  updateAndRenderFireflies();
  drawHUD();

  let leftHand = null;
  let rightHand = null;

  if (Array.isArray(hands) && hands.length > 0) {
    for (let hand of hands) {
      if (hand && hand.keypoints && hand.keypoints.length >= 21) {
        let wristX = mapCameraPoint(hand.keypoints[0]).x;
        let handedness = getHandedness(hand);
        if (handedness === "left") {
          if (!leftHand) leftHand = hand;
          trackedLeftWristX = wristX;
        } else if (handedness === "right") {
          if (!rightHand) rightHand = hand;
          trackedRightWristX = wristX;
        } else if (!leftHand && !rightHand) {
          let closerToRight = trackedRightWristX !== null &&
            (trackedLeftWristX === null ||
              abs(wristX - trackedRightWristX) <= abs(wristX - trackedLeftWristX));
          if (closerToRight || (trackedLeftWristX === null && wristX >= width / 2)) {
            rightHand = hand;
            trackedRightWristX = wristX;
          } else {
            leftHand = hand;
            trackedLeftWristX = wristX;
          }
        } else if (!leftHand) {
          leftHand = hand;
          trackedLeftWristX = wristX;
        } else if (!rightHand) {
          rightHand = hand;
          trackedRightWristX = wristX;
        }
      }
    }
  }

  let shouldFinishPerformance = updateEndingGesture();
  let isEndingGestureActive = endingGestureFrames > 0;
  updatePinkyTransposeGesture(rightHand);
  let performanceActive = false;

  // 1. 左手處理 (防大拇指誤判)
  if (!isEndingGestureActive && leftHand && leftHand.keypoints && leftHand.keypoints.length >= 21) {
    let pts = leftHand.keypoints;
    let count = countChordFingers(pts);
    let isSeven = checkSevenGestureStrict(pts);
    let isSix = checkSixGestureStrict(pts);

    let detectedDegree = stableDegree;

    if (isSeven) {
      detectedDegree = 6; // 7級 (vii°)
    } else if (isSix) {
      detectedDegree = 5; // 6級 (vi)
    } else {
      if (count >= 1 && count <= 5) {
        detectedDegree = count - 1;
      }
    }

    if (detectedDegree === rawDegree) {
      degreeHoldFrames++;
      if (degreeHoldFrames >= LEFT_DEBOUNCE_THRESHOLD) {
        stableDegree = detectedDegree;
      }
    } else {
      rawDegree = detectedDegree;
      degreeHoldFrames = 0;
    }
    
    emitHandParticles(pts, color(...HAND_COLORS.left));
  }

  // 2. 右手處理
  if (rightHand && rightHand.keypoints && rightHand.keypoints.length >= 21) {
    let pts = rightHand.keypoints;
    let indexExtended = isFingerExtended(pts, 5, 6, 8);
    let middleExtended = isFingerExtended(pts, 9, 10, 12);
    let thumbExtended = isThumbExtended(pts);
    let isActiveGesture = thumbExtended || indexExtended || middleExtended;
    performanceActive = isActiveGesture;

    let cameraFrame = getCameraFrame();
    let wristY = mapCameraPoint(pts[0]).y;

    if (!isEndingGestureActive) {
      // 中指獨立控制高八度根音
      if (middleExtended === rawOctaveHigh) {
        octaveHoldFrames++;
        if (octaveHoldFrames >= RIGHT_DEBOUNCE_THRESHOLD) {
          stableOctaveHigh = middleExtended;
        }
      } else {
        rawOctaveHigh = middleExtended;
        octaveHoldFrames = 0;
      }

      // 食指獨立控制屬七和弦
      let detectedType = indexExtended ? "dom7" : "triad";

      if (detectedType === rawChordType) {
        chordTypeHoldFrames++;
        if (chordTypeHoldFrames >= RIGHT_DEBOUNCE_THRESHOLD) {
          stableChordType = detectedType;
        }
      } else {
        rawChordType = detectedType;
        chordTypeHoldFrames = 0;
      }

      // 大拇指獨立控制低八度根音
      if (thumbExtended === rawBassRoot) {
        bassRootHoldFrames++;
        if (bassRootHoldFrames >= RIGHT_DEBOUNCE_THRESHOLD) {
          stableBassRoot = thumbExtended;
        }
      } else {
        rawBassRoot = thumbExtended;
        bassRootHoldFrames = 0;
      }
    }

    if (isActiveGesture) {
      emitHandParticles(pts, color(...HAND_COLORS.right));
    }

    if (isAudioStarted) {
      updateMasterGainForGesture(true, wristY, cameraFrame);

      if (!isEndingGestureActive && masterFilter && masterFilter.frequency) {
        masterFilter.frequency.rampTo(
          map(wristY, cameraFrame.y + cameraFrame.height, cameraFrame.y, 400, 3800),
          FADE_IN_TIME
        );
      }

      if (!isEndingGestureActive &&
          (stableDegree !== lastDegree || stableChordType !== lastChordType ||
            stableOctaveHigh !== lastOctaveState || stableBassRoot !== lastBassRootState)) {
        if (playbackMode === "arpeggio") {
          queueArpeggioChordChange();
        } else {
          updateContinuousChordHz(false);
        }
        lastDegree = stableDegree;
        lastChordType = stableChordType;
        lastOctaveState = stableOctaveHigh;
        lastBassRootState = stableBassRoot;
      }

    } else {
      updateMasterGainForGesture(false);
      lastDegree = -1;
    }
  } else {
    updateMasterGainForGesture(false);
    lastDegree = -1;
    lastChordType = "";
  }

  recordPerformanceChord(performanceActive);
  updateArpeggioPlayback();
  liveWaveActivity = lerp(liveWaveActivity, performanceActive ? 1 : 0, 0.08);
  if (shouldFinishPerformance) {
    finishPerformance();
    drawPerformanceEndScreen();
    return;
  }

  drawResonanceFilaments();
  updateAndRenderParticles();
}

function updateMasterGainForGesture(hasRightHand, wristY, cameraFrame) {
  if (!isAudioStarted || !masterGain || !masterGain.gain) return;

  let targetGain = 0;
  let rampDuration = 0.1;
  if (endingGestureFrames > 0) {
    let fadeProgress = constrain(endingGestureFrames / ENDING_GESTURE_HOLD_FRAMES, 0, 1);
    targetGain = lastActiveMasterGain * (1 - fadeProgress);
  } else if (hasRightHand && cameraFrame) {
    targetGain = constrain(
      map(
        wristY,
        cameraFrame.y + cameraFrame.height * 0.9,
        cameraFrame.y + cameraFrame.height * 0.1,
        0.0,
        0.65
      ),
      0.0,
      0.65
    );
    lastActiveMasterGain = targetGain;
  } else {
    rampDuration = FADE_OUT_TIME;
  }

  masterGain.gain.rampTo(targetGain, rampDuration);
}

function drawAnimatedBackground() {
  let targetColor = degreeColors[stableDegree] || degreeColors[0];
  for (let i = 0; i < currentGlowColor.length; i++) {
    currentGlowColor[i] += (targetColor[i] - currentGlowColor[i]) * 0.008;
    currentWaveColor[i] += (targetColor[i] - currentWaveColor[i]) * 0.0045;
  }

  let [r, g, b] = currentGlowColor.map(value => Math.round(value));
  let ctx = drawingContext;
  let centerX = width / 2;
  let centerY = height * 0.58;
  let glowRadius = sqrt(width * width + height * height) * 0.84;
  let centerR = round(r + (255 - r) * 0.48);
  let centerG = round(g + (255 - g) * 0.48);
  let centerB = round(b + (255 - b) * 0.48);

  push();
  noStroke();
  fill(22, 14, 10);
  rect(0, 0, width, height);

  if (showCameraFeed && video && video.elt && video.elt.readyState >= 2) {
    let cameraFrame = getCameraFrame();
    push();
    translate(cameraFrame.x + cameraFrame.width, cameraFrame.y);
    scale(-1, 1);
    image(video, 0, 0, cameraFrame.width, cameraFrame.height);
    pop();

    fill(22, 14, 10, 105);
    rect(cameraFrame.x, cameraFrame.y, cameraFrame.width, cameraFrame.height);
  }

  ctx.save();
  let glow = ctx.createRadialGradient(centerX, centerY, 0, centerX, centerY, glowRadius);
  glow.addColorStop(0, `rgba(${centerR}, ${centerG}, ${centerB}, 0.24)`);
  glow.addColorStop(0.16, `rgba(${r}, ${g}, ${b}, 0.18)`);
  glow.addColorStop(0.42, `rgba(${r}, ${g}, ${b}, 0.08)`);
  glow.addColorStop(0.76, `rgba(${r}, ${g}, ${b}, 0.025)`);
  glow.addColorStop(1, `rgba(${r}, ${g}, ${b}, 0)`);
  ctx.fillStyle = glow;
  ctx.fillRect(0, 0, width, height);
  ctx.restore();
  drawLiveWaveField();
  pop();
}

function drawLiveWaveField() {
  let ctx = drawingContext;
  let time = frameCount * 0.006;
  let centerY = height * 0.57;
  let amplitude = height * (0.025 + liveWaveActivity * 0.04);
  let baseColor = currentWaveColor.map(value => Math.round(value));
  let colors = [
    baseColor.map(value => Math.round(value + (255 - value) * 0.28)),
    baseColor,
    baseColor.map(value => Math.round(value * 0.72)),
    baseColor.map(value => Math.round(value + (255 - value) * 0.12))
  ];
  let laneSpacing = height * 0.027;
  let samples = 180;
  let margin = width * 0.03;

  ctx.save();
  ctx.globalCompositeOperation = "screen";
  ctx.lineCap = "round";
  ctx.lineJoin = "round";

  for (let lane = 0; lane < colors.length; lane++) {
    let colorSet = colors[lane];
    let laneCenter = centerY + (lane - 1.5) * laneSpacing;
    let phase = lane * 0.46 + time * (0.5 + liveWaveActivity * 0.34);
    let waveY = function(t, offset) {
      let longWave = sin(t * TWO_PI * 1.28 + phase + offset * 0.045);
      let softBend = sin(t * TWO_PI * 0.56 - phase * 0.64 + offset * 0.018);
      return laneCenter + offset + amplitude * (longWave * 0.76 + softBend * 0.24);
    };

    ctx.beginPath();
    for (let i = 0; i <= samples; i++) {
      let t = i / samples;
      let x = -margin + (width + margin * 2) * t;
      let y = waveY(t, 0);
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    }
    ctx.strokeStyle = `rgba(${colorSet[0]}, ${colorSet[1]}, ${colorSet[2]}, ${0.045 + liveWaveActivity * 0.08})`;
    ctx.lineWidth = 12 + liveWaveActivity * 10;
    ctx.shadowColor = `rgba(${colorSet[0]}, ${colorSet[1]}, ${colorSet[2]}, 0.55)`;
    ctx.shadowBlur = 16 + liveWaveActivity * 18;
    ctx.stroke();
    ctx.shadowBlur = 0;

    for (let strand = -2; strand <= 2; strand++) {
      if (strand === 0) continue;
      let offset = strand * (4 + liveWaveActivity * 5);
      ctx.beginPath();
      for (let i = 0; i <= samples; i++) {
        let t = i / samples;
        let x = -margin + (width + margin * 2) * t;
        let y = waveY(t, offset);
        if (i === 0) ctx.moveTo(x, y);
        else ctx.lineTo(x, y);
      }
      let alpha = strand % 2 === 0 ? 0.12 : 0.08;
      ctx.strokeStyle = `rgba(${colorSet[0]}, ${colorSet[1]}, ${colorSet[2]}, ${alpha + liveWaveActivity * 0.075})`;
      ctx.lineWidth = strand === -2 || strand === 2 ? 0.65 : 0.9;
      ctx.stroke();
    }

    ctx.beginPath();
    for (let i = 0; i <= samples; i++) {
      let t = i / samples;
      let x = -margin + (width + margin * 2) * t;
      let y = waveY(t, 0);
      if (i === 0) ctx.moveTo(x, y);
      else ctx.lineTo(x, y);
    }
    ctx.strokeStyle = `rgba(255, 246, 230, ${0.08 + liveWaveActivity * 0.14})`;
    ctx.lineWidth = 0.75;
    ctx.stroke();
  }
  ctx.restore();
}

function getCameraFrame() {
  let sourceSize = getCameraSourceSize();
  if (!sourceSize.width || !sourceSize.height) {
    return { x: 0, y: 0, width, height };
  }

  let scaleFactor = min(width / sourceSize.width, height / sourceSize.height);
  let frameWidth = sourceSize.width * scaleFactor;
  let frameHeight = sourceSize.height * scaleFactor;
  return {
    x: (width - frameWidth) / 2,
    y: (height - frameHeight) / 2,
    width: frameWidth,
    height: frameHeight
  };
}

function getCameraSourceSize() {
  if (!video) return { width: 0, height: 0 };
  return {
    width: (video.elt && video.elt.videoWidth) || video.width,
    height: (video.elt && video.elt.videoHeight) || video.height
  };
}

function mapCameraPoint(point) {
  let cameraFrame = getCameraFrame();
  let pointWidth = video.width || getCameraSourceSize().width;
  let pointHeight = video.height || getCameraSourceSize().height;
  return {
    x: cameraFrame.x + point.x / pointWidth * cameraFrame.width,
    y: cameraFrame.y + point.y / pointHeight * cameraFrame.height
  };
}
function updateContinuousChordHz(isInstant) {
  if (!oscNodes || oscNodes.length < 6) return;

  let chordHzArray = getChordHzArray(currentKeyIndex, stableDegree, stableChordType, stableBassRoot, stableOctaveHigh);
  let duration = isInstant ? 0.01 : slideSpeedTime;
  let instrumentGain = instrumentPresets[currentInstrument].gain;

  if (playbackMode === "arpeggio") {
    let transitionDuration = 0.01;
    if (isAudioStarted) {
      let cycleStart = millis();
      activateArpeggioChord(chordHzArray, cycleStart, transitionDuration);
      nextArpeggioCycleAt = cycleStart + getArpeggioInterval();
    } else {
      activeArpeggioNotes = [];
      pendingArpeggioNotes = null;
      arpeggioEvents = [];
      nextArpeggioCycleAt = 0;
    }
    arpeggioMeterCycleCount = 0;
    return;
  }

  arpeggioVoicesActive.fill(false);
  activeArpeggioNotes = [];
  pendingArpeggioNotes = null;
  arpeggioEvents = [];
  nextArpeggioCycleAt = 0;
  arpeggioMeterCycleCount = 0;
  for (let i = 0; i < 6; i++) {
    let isActive = i < chordHzArray.length;
    let targetHz = isActive ? chordHzArray[i] : 261.63;

    if (oscNodes[i] && oscNodes[i].frequency) {
      oscNodes[i].frequency.rampTo(targetHz, duration);
    }

    if (gainNodes[i] && gainNodes[i].gain) {
      let targetGain = !isActive ? 0 : (i === 0 ? 0.9 : 0.28) * instrumentGain;
      gainNodes[i].gain.rampTo(targetGain, duration);
    }
  }
}

function getArpeggioInterval() {
  return 60000 / arpeggioBpm;
}

function getArpeggioNoteInterval() {
  return ARPEGGIO_BASE_NOTE_INTERVAL * ARPEGGIO_BASE_BPM / arpeggioBpm;
}

function areArpeggioNotesEqual(first, second) {
  if (first.length !== second.length) return false;
  return first.every((frequency, index) => abs(frequency - second[index]) < 0.01);
}

function queueArpeggioChordChange() {
  let notes = getChordHzArray(currentKeyIndex, stableDegree, stableChordType, stableBassRoot, stableOctaveHigh);
  pendingArpeggioNotes = areArpeggioNotesEqual(notes, activeArpeggioNotes) ? null : notes;
}

function activateArpeggioChord(notes, startAt, transitionDuration) {
  arpeggioEvents = [];
  activeArpeggioNotes = [...notes];
  pendingArpeggioNotes = null;
  arpeggioVoicesActive.fill(false);
  for (let i = 0; i < gainNodes.length; i++) {
    if (gainNodes[i] && gainNodes[i].gain) gainNodes[i].gain.rampTo(0, transitionDuration);
    if (oscNodes[i] && notes[i] !== undefined) {
      oscNodes[i].frequency.rampTo(notes[i], transitionDuration);
    }
  }
  scheduleArpeggioCycle(activeArpeggioNotes, startAt);
}

function scheduleArpeggioCycle(notes, startAt) {
  if (notes.length === 0) return;

  let noteInterval = getArpeggioNoteInterval();
  for (let i = 0; i < notes.length; i++) {
    arpeggioEvents.push({
      at: startAt + i * noteInterval,
      frequency: notes[i],
      voiceIndex: i
    });
  }
  arpeggioEvents.sort((a, b) => a.at - b.at);
}

function playArpeggioNote(frequency, voiceIndex) {
  if (!Number.isFinite(frequency) || !oscNodes[voiceIndex] || !gainNodes[voiceIndex]) return;

  let targetGain = 0.45 * instrumentPresets[currentInstrument].gain;
  oscNodes[voiceIndex].frequency.rampTo(frequency, 0.01);
  let gain = gainNodes[voiceIndex].gain;
  if (arpeggioVoicesActive[voiceIndex]) {
    let now = Tone.now();
    gain.cancelScheduledValues(now);
    gain.setValueAtTime(gain.value, now);
    gain.linearRampToValueAtTime(0, now + 0.012);
    gain.setValueAtTime(0, now + 0.013);
    gain.linearRampToValueAtTime(targetGain, now + 0.035);
  } else {
    gain.rampTo(targetGain, 0.02);
  }
  arpeggioVoicesActive[voiceIndex] = true;
}

function updateArpeggioPlayback() {
  if (!isAudioStarted || playbackMode !== "arpeggio" || isPerformanceEnded) return;

  let now = millis();
  if (activeArpeggioNotes.length === 0) return;
  let interval = getArpeggioInterval();
  while (now >= nextArpeggioCycleAt) {
    let isBarBoundary = arpeggioMeter === 0 || arpeggioMeterCycleCount === 0;
    if (pendingArpeggioNotes && isBarBoundary) {
      activateArpeggioChord(pendingArpeggioNotes, nextArpeggioCycleAt, 0.01);
    } else {
      scheduleArpeggioCycle(activeArpeggioNotes, nextArpeggioCycleAt);
    }
    if (arpeggioMeter > 0) {
      arpeggioMeterCycleCount = (arpeggioMeterCycleCount + 1) % arpeggioMeter;
    }
    nextArpeggioCycleAt += interval;
    if (nextArpeggioCycleAt <= now) {
      nextArpeggioCycleAt = now + interval;
      break;
    }
  }

  while (arpeggioEvents.length > 0 && arpeggioEvents[0].at <= now) {
    let event = arpeggioEvents.shift();
    playArpeggioNote(event.frequency, event.voiceIndex);
  }
}

function getChordHzArray(keyIdx, degree, chordType, hasBassRoot, hasHighRoot) {
  let safeDegree = (degree >= 0 && degree < scaleDegreeOffsets.length) ? degree : 0;
  let offsets = getChordIntervals(safeDegree, chordType);

  let rootMidi = 60 + getNoteSemitone(baseNotes[keyIdx]) + chordRootOffsets[safeDegree];
  let midis = offsets.map(offset => rootMidi + offset - chordRootOffsets[safeDegree]);

  if (hasBassRoot) {
    midis.push(rootMidi - 12);
  }

  if (hasHighRoot) {
    midis.push(rootMidi + 12);
  }

  midis.sort((a, b) => a - b);

  return midis.map(m => {
    try {
      return Tone.Frequency(m, "midi").toFrequency();
    } catch(e) {
      return 261.63;
    }
  });
}

function getNoteSemitone(noteStr) {
  let idx = baseNotes.indexOf(noteStr);
  return idx !== -1 ? idx : 0;
}

function getChordIntervals(degree, chordType) {
  let intervals = [...scaleDegreeOffsets[degree]];

  if (chordType === "dom7") {
    intervals.push(intervals[0] + 10);
  } else if (chordType === "diatonic7") {
    let seventh = (degree === 0 || degree === 3) ? 11 : 10;
    intervals.push(intervals[0] + seventh);
  }

  return intervals;
}

function getChordLabel(keyIdx, degree, chordType) {
  let safeDegree = constrain(degree, 0, chordRootOffsets.length - 1);
  let rootIndex = (keyIdx + chordRootOffsets[safeDegree]) % baseNotes.length;
  let root = baseNotes[rootIndex];
  let intervals = getChordIntervals(safeDegree, chordType);
  let triad = intervals.slice(0, 3);
  let suffix = chordQualities[safeDegree];
  let romanNumerals = ["Ⅰ", "ii", "iii", "Ⅳ", "Ⅴ", "vi", "vii°"];

  if (intervals.length === 4) {
    let seventhInterval = intervals[3] - intervals[0];
    if (triad[0] === 0 && triad[1] === 4 && seventhInterval === 11) {
      suffix = "maj7";
    } else if (chordQualities[safeDegree] === "dim") {
      suffix = "ø7";
    } else if (chordQualities[safeDegree] === "m") {
      suffix = "m7";
    } else {
      suffix = "7";
    }
  }

  return `${romanNumerals[safeDegree]} ( ${root}${suffix} )`;
}

// ---- 精準幾何判定防護區 (防大拇指誤判重構) ----

function countChordFingers(pts) {
  if (!pts || pts.length < 21) return 0;
  let indexExtended = isFingerExtended(pts, 5, 6, 8);
  let middleExtended = isFingerExtended(pts, 9, 10, 12);
  let ringExtended = isFingerExtended(pts, 13, 14, 16);
  let pinkyExtended = isFingerExtended(pts, 17, 18, 20);
  let count = [indexExtended, middleExtended, ringExtended, pinkyExtended]
    .filter(Boolean).length;
  if (count === 4 && isThumbExtended(pts, 1.1)) count++;
  return count;
}

function countExtendedFingersAccurate(pts) {
  if (!pts || pts.length < 21) return 0;
  let count = 0;
  if (isFingerExtended(pts, 5, 6, 8)) count++;
  if (isFingerExtended(pts, 9, 10, 12)) count++;
  if (isFingerExtended(pts, 13, 14, 16)) count++;
  if (isFingerExtended(pts, 17, 18, 20)) count++;
  if (isThumbExtended(pts, 1.1)) count++;
  return count;
}

function pointDistance(a, b) {
  return dist(a.x, a.y, b.x, b.y);
}

function jointAngle(first, vertex, last) {
  let firstAngle = atan2(first.y - vertex.y, first.x - vertex.x);
  let lastAngle = atan2(last.y - vertex.y, last.x - vertex.x);
  let angle = abs(degrees(firstAngle - lastAngle));
  return angle > 180 ? 360 - angle : angle;
}

function isFingerExtended(pts, mcpIndex, pipIndex, tipIndex) {
  let wrist = pts[0];
  let mcp = pts[mcpIndex];
  let pip = pts[pipIndex];
  let dip = pts[tipIndex - 1];
  let tip = pts[tipIndex];
  let palmLength = max(pointDistance(wrist, pts[9]), 1);
  let tipRadius = pointDistance(tip, wrist);
  let pipRadius = pointDistance(pip, wrist);
  let extensionMargin = palmLength * 0.08;
  let pipAngle = jointAngle(mcp, pip, dip);
  let dipAngle = jointAngle(pip, dip, tip);

  return tipRadius > pipRadius + extensionMargin && pipAngle > 142 && dipAngle > 135;
}

function isThumbExtended(pts, extensionFactor = 1) {
  let wrist = pts[0];
  let palmWidth = max(pointDistance(pts[5], pts[17]), 1);
  let tipRadius = pointDistance(pts[4], wrist);
  let ipRadius = pointDistance(pts[3], wrist);
  let tipToIndexMcp = pointDistance(pts[4], pts[5]);
  let ipToIndexMcp = pointDistance(pts[3], pts[5]);
  let extensionAngle = jointAngle(pts[2], pts[3], pts[4]);
  let thumbAbducted = tipToIndexMcp > ipToIndexMcp + palmWidth * 0.08 * extensionFactor;

  return thumbAbducted &&
    tipRadius > ipRadius + palmWidth * 0.1 * extensionFactor &&
    extensionAngle > 135 &&
    isThumbPointingOutward(pts, palmWidth);
}

function isThumbPointingOutward(pts, palmWidth = pointDistance(pts[5], pts[17])) {
  let indexMcp = pts[5];
  let pinkyMcp = pts[17];
  let thumbTip = pts[4];
  let axisX = pinkyMcp.x - indexMcp.x;
  let axisY = pinkyMcp.y - indexMcp.y;
  let thumbX = thumbTip.x - indexMcp.x;
  let thumbY = thumbTip.y - indexMcp.y;
  let projection = (thumbX * axisX + thumbY * axisY) / (palmWidth * palmWidth);

  return projection < 0.05;
}

// 嚴格「比 7」(大拇指 + 食指，其餘手指必須明確屈曲)
function checkSevenGestureStrict(pts) {
  if (!pts || pts.length < 21) return false;

  // 1. 中指只要伸直，直接排除比 7
  let middleExtended = isFingerExtended(pts, 9, 10, 12);
  if (middleExtended) return false;

  let thumbExtended = isThumbExtended(pts, 1.1);
  let indexExtended = isFingerExtended(pts, 5, 6, 8);
  let ringFolded = !isFingerExtended(pts, 13, 14, 16);
  let pinkyFolded = !isFingerExtended(pts, 17, 18, 20);

  return thumbExtended && indexExtended && ringFolded && pinkyFolded;
}

function checkEightGestureStrict(pts) {
  if (!pts || pts.length < 21) return false;

  let thumbExtended = isThumbExtended(pts);
  let indexExtended = isFingerExtended(pts, 5, 6, 8);
  let middleExtended = isFingerExtended(pts, 9, 10, 12);
  let ringFolded = !isFingerExtended(pts, 13, 14, 16);
  let pinkyFolded = !isFingerExtended(pts, 17, 18, 20);

  return thumbExtended && indexExtended && middleExtended && ringFolded && pinkyFolded;
}

function checkSixGestureStrict(pts) {
  if (!pts || pts.length < 21) return false;

  let thumbExtended = isThumbExtended(pts);
  let pinkyExtended = isFingerExtended(pts, 17, 18, 20);
  let indexFolded = !isFingerExtended(pts, 5, 6, 8);
  let middleFolded = !isFingerExtended(pts, 9, 10, 12);
  let ringFolded = !isFingerExtended(pts, 13, 14, 16);

  return thumbExtended && pinkyExtended && indexFolded && middleFolded && ringFolded;
}

function getHandedness(hand) {
  let value = hand.handedness || hand.label || hand.hand;
  if (typeof value !== "string") return "";

  let normalized = value.toLowerCase();
  if (normalized.includes("left")) return "left";
  if (normalized.includes("right")) return "right";
  return "";
}

function updateKeySelectUI() {
  let select = document.getElementById("key-select");
  if (select) select.value = baseNotes[currentKeyIndex];
}

function transposeKey(semitones) {
  currentKeyIndex = (currentKeyIndex + semitones + baseNotes.length) % baseNotes.length;
  updateKeySelectUI();
  if (playbackMode === "arpeggio") {
    queueArpeggioChordChange();
  } else {
    updateContinuousChordHz(false);
  }
}

function isTransposePinkyExtended(pts, wasExtended = false) {
  if (!pts || pts.length < 21) return false;
  let wrist = pts[0];
  let palmLength = max(pointDistance(wrist, pts[9]), 1);
  let tipRadius = pointDistance(pts[20], wrist);
  let pipRadius = pointDistance(pts[18], wrist);
  let extensionAngle = jointAngle(pts[17], pts[18], pts[20]);
  let pinkyIsExtended = wasExtended
    ? extensionAngle > 142 && tipRadius > pipRadius - palmLength * 0.02
    : isFingerExtended(pts, 17, 18, 20) && extensionAngle > 155;
  if (!pinkyIsExtended) return false;

  let indexFolded = !isFingerExtended(pts, 5, 6, 8);
  let middleFolded = !isFingerExtended(pts, 9, 10, 12);
  let ringFolded = !isFingerExtended(pts, 13, 14, 16);
  return indexFolded && middleFolded && ringFolded;
}

function getPalmTiltDegrees(pts) {
  let wrist = mapCameraPoint(pts[0]);
  let middleMcp = mapCameraPoint(pts[9]);
  return degrees(atan2(middleMcp.x - wrist.x, wrist.y - middleMcp.y));
}

function angleDifferenceDegrees(angle, reference) {
  let difference = angle - reference;
  while (difference > 180) difference -= 360;
  while (difference < -180) difference += 360;
  return difference;
}

function normalizeDegrees(angle) {
  while (angle > 180) angle -= 360;
  while (angle < -180) angle += 360;
  return angle;
}

function updatePinkyTransposeGesture(hand) {
  if (!hand || !hand.keypoints || hand.keypoints.length < 21 || !video) {
    transposeHandDetected = false;
    transposeTiltOffset = null;
    transposeCandidateDirection = 0;
    transposeMissingFrames++;
    if (transposeMissingFrames <= TRANSPOSE_TRACKING_GRACE_FRAMES) return;

    transposeNeutralTilt = null;
    smoothedTransposeTilt = null;
    transposeTiltDwellFrames = 0;
    transposeNeutralDwellFrames = 0;
    transposeTiltLatched = false;
    transposeTiltLatchedDirection = 0;
    transposeTiltNeutralCrossed = false;
    transposePinkyHoldFrames = 0;
    rawTransposePinkyPose = false;
    stableTransposePinkyPose = false;
    return;
  }

  transposeMissingFrames = 0;
  transposeHandDetected = true;
  let pts = hand.keypoints;
  let pinkyRaised = isTransposePinkyExtended(pts, stableTransposePinkyPose);

  if (pinkyRaised === rawTransposePinkyPose) {
    transposePinkyHoldFrames++;
  } else {
    rawTransposePinkyPose = pinkyRaised;
    transposePinkyHoldFrames = 0;
  }

  let poseChanged = transposePinkyHoldFrames >= TRANSPOSE_PINKY_DEBOUNCE_FRAMES &&
    stableTransposePinkyPose !== rawTransposePinkyPose;
  if (poseChanged) {
    stableTransposePinkyPose = rawTransposePinkyPose;
    if (!stableTransposePinkyPose) {
      transposeNeutralTilt = null;
      smoothedTransposeTilt = null;
      transposeTiltDwellFrames = 0;
      transposeNeutralDwellFrames = 0;
      transposeTiltLatched = false;
      transposeTiltLatchedDirection = 0;
      transposeTiltNeutralCrossed = false;
    } else {
      let initialTilt = getPalmTiltDegrees(pts);
      transposeNeutralTilt = initialTilt;
      smoothedTransposeTilt = initialTilt;
      transposeTiltDwellFrames = 0;
      transposeNeutralDwellFrames = 0;
      transposeTiltLatched = false;
      transposeTiltLatchedDirection = 0;
      transposeTiltNeutralCrossed = false;
      transposeTiltOffset = null;
      transposeCandidateDirection = 0;
      return;
    }
  }
  if (!stableTransposePinkyPose) {
    transposeTiltOffset = null;
    transposeCandidateDirection = 0;
    return;
  }

  let rawTilt = getPalmTiltDegrees(pts);
  let frameTiltChange = angleDifferenceDegrees(rawTilt, smoothedTransposeTilt);
  smoothedTransposeTilt = normalizeDegrees(
    smoothedTransposeTilt + frameTiltChange * TRANSPOSE_TILT_SMOOTHING
  );
  let tiltFromNeutral = angleDifferenceDegrees(smoothedTransposeTilt, transposeNeutralTilt);

  let direction = 0;
  if (tiltFromNeutral >= TRANSPOSE_TILT_THRESHOLD) direction = 1;
  else if (tiltFromNeutral <= -TRANSPOSE_TILT_THRESHOLD) direction = -1;
  transposeTiltOffset = tiltFromNeutral;
  transposeCandidateDirection = direction;

  if (transposeTiltLatched) {
    if (abs(tiltFromNeutral) <= TRANSPOSE_TILT_RESET_THRESHOLD) {
      transposeTiltNeutralCrossed = true;
      transposeNeutralDwellFrames++;
      if (transposeNeutralDwellFrames >= TRANSPOSE_TILT_RESET_FRAMES) {
        transposeNeutralTilt = smoothedTransposeTilt;
        transposeTiltLatched = false;
        transposeTiltLatchedDirection = 0;
        transposeTiltNeutralCrossed = false;
        transposeNeutralDwellFrames = 0;
        transposeTiltDwellFrames = 0;
      }
    } else {
      transposeNeutralDwellFrames = 0;
      if (tiltFromNeutral * transposeTiltLatchedDirection < 0) {
        transposeTiltNeutralCrossed = true;
      }
    }

    if (transposeTiltNeutralCrossed &&
        direction !== 0 &&
        direction !== transposeTiltLatchedDirection) {
      transposeTiltDwellFrames++;
      if (transposeTiltDwellFrames >= TRANSPOSE_TILT_REVERSE_DWELL_FRAMES) {
        applyPinkyTranspose(direction);
        transposeTiltLatchedDirection = direction;
        transposeTiltNeutralCrossed = false;
        transposeTiltDwellFrames = 0;
      }
    } else {
      transposeTiltDwellFrames = 0;
      if (direction === transposeTiltLatchedDirection) {
        transposeTiltNeutralCrossed = false;
      }
    }
    return;
  }

  if (direction === 0) {
    transposeTiltDwellFrames = 0;
    return;
  }

  transposeTiltDwellFrames++;
  if (transposeTiltDwellFrames < TRANSPOSE_TILT_DWELL_FRAMES) return;

  applyPinkyTranspose(direction);
  transposeTiltLatched = true;
  transposeTiltLatchedDirection = direction;
  transposeTiltNeutralCrossed = false;
  transposeNeutralDwellFrames = 0;
}

function applyPinkyTranspose(semitones) {
  transposeKey(semitones);
}

function handleTransposeShortcut(event) {
  if (event.repeat || event.altKey || event.ctrlKey || event.metaKey) return;
  let tutorialOverlay = document.getElementById("tutorial-overlay");
  if (tutorialOverlay && !tutorialOverlay.hidden) return;

  let targetTag = event.target && event.target.tagName;
  if (targetTag === "INPUT" || targetTag === "SELECT" || targetTag === "TEXTAREA" ||
      (event.target && event.target.isContentEditable)) return;

  if (event.key.toLowerCase() === "c") {
    showCameraFeed = !showCameraFeed;
    event.preventDefault();
    return;
  }

  if (event.key.toLowerCase() === "d") {
    showTransposeDebug = !showTransposeDebug;
    event.preventDefault();
    return;
  }

  let semitones = event.key === "ArrowRight" ? 1 :
    event.key === "ArrowLeft" ? -1 : 0;
  if (semitones === 0) return;

  event.preventDefault();
  transposeKey(semitones);
}

function changeKey(val) {
  currentKeyIndex = baseNotes.indexOf(val);
  if (playbackMode === "arpeggio") {
    queueArpeggioChordChange();
  } else {
    updateContinuousChordHz(false);
  }
}

function changeInstrument(instrument) {
  if (!Object.prototype.hasOwnProperty.call(instrumentPresets, instrument)) {
    console.error("Unknown instrument preset:", instrument);
    return;
  }

  currentInstrument = instrument;
  let preset = instrumentPresets[currentInstrument];

  for (let osc of oscNodes) {
    if (!osc) continue;
    setOscillatorInstrument(osc, preset);
  }

  if (masterFilter && masterFilter.Q) {
    masterFilter.Q.rampTo(preset.filterQ, 0.1);
  }
  if (bassFilter && bassFilter.Q) {
    bassFilter.Q.rampTo(preset.filterQ, 0.1);
  }

  if (playbackMode === "arpeggio") {
    let targetGain = 0.45 * preset.gain;
    for (let i = 0; i < gainNodes.length; i++) {
      if (arpeggioVoicesActive[i] && gainNodes[i] && gainNodes[i].gain) {
        gainNodes[i].gain.rampTo(targetGain, 0.1);
      }
    }
  } else {
    updateContinuousChordHz(false);
  }
}

function changePlaybackMode(mode) {
  if (mode !== "chord" && mode !== "arpeggio") {
    console.error("Unknown playback mode:", mode);
    return;
  }

  playbackMode = mode;
  let bpmLabel = document.getElementById("bpm-label");
  let bpmInput = document.getElementById("bpm-input");
  let showBpm = mode === "arpeggio";
  if (bpmLabel) bpmLabel.hidden = !showBpm;
  if (bpmInput) bpmInput.hidden = !showBpm;
  updateArpeggioMeterControls();
  if (arpeggioReverbSend && arpeggioReverbSend.gain) {
    arpeggioReverbSend.gain.rampTo(showBpm ? 0.18 : 0, 0.15);
  }
  updateContinuousChordHz(true);
}

function updateArpeggioMeterControls() {
  let showControls = playbackMode === "arpeggio";
  let meterLabel = document.getElementById("meter-label");
  let meterSelect = document.getElementById("meter-select");
  let meterCountInput = document.getElementById("meter-count-input");
  let meterCountUnit = document.getElementById("meter-count-unit");
  let showCustomCount = showControls && meterSelect && meterSelect.value === "5plus";

  if (meterLabel) meterLabel.hidden = !showControls;
  if (meterSelect) meterSelect.hidden = !showControls;
  if (meterCountInput) meterCountInput.hidden = !showCustomCount;
  if (meterCountUnit) meterCountUnit.hidden = !showCustomCount;
}

function changeArpeggioMeter(value) {
  let meterSelect = document.getElementById("meter-select");
  let meterCountInput = document.getElementById("meter-count-input");
  if (!["none", "1", "2", "3", "4", "5plus"].includes(value)) {
    console.error("Unknown arpeggio meter:", value);
    if (meterSelect) {
      meterSelect.value = arpeggioMeter === 0
        ? "none"
        : (arpeggioMeter <= 4 ? String(arpeggioMeter) : "5plus");
    }
    return;
  }

  if (value === "none") {
    arpeggioMeter = 0;
  } else if (value === "5plus") {
    let count = Number(meterCountInput && meterCountInput.value);
    arpeggioMeter = Number.isSafeInteger(count) && count >= 5 ? count : 5;
    if (meterCountInput) meterCountInput.value = String(arpeggioMeter);
  } else {
    arpeggioMeter = Number(value);
  }
  arpeggioMeterCycleCount = 0;
  updateArpeggioMeterControls();
}

function changeArpeggioMeterCount(value) {
  let meterSelect = document.getElementById("meter-select");
  let meterCountInput = document.getElementById("meter-count-input");
  let count = Number(value);
  if (!meterSelect || meterSelect.value !== "5plus" || !meterCountInput) return;
  if (!Number.isSafeInteger(count) || count < 5 || value === "") {
    meterCountInput.value = String(arpeggioMeter);
    return;
  }

  arpeggioMeter = count;
  meterCountInput.value = String(arpeggioMeter);
  arpeggioMeterCycleCount = 0;
}

function changeBpm(value) {
  let bpm = Number(value);
  let input = document.getElementById("bpm-input");
  if (!Number.isFinite(bpm) || value === "") {
    if (input) input.value = String(arpeggioBpm);
    return;
  }

  arpeggioBpm = constrain(Math.round(bpm), 30, 240);
  if (input) input.value = String(arpeggioBpm);
  if (playbackMode === "arpeggio") {
    let now = millis();
    if (activeArpeggioNotes.length > 0) {
      arpeggioEvents = [];
      scheduleArpeggioCycle(activeArpeggioNotes, now);
    }
    nextArpeggioCycleAt = now + getArpeggioInterval();
    arpeggioMeterCycleCount = 0;
  }
}

function adjustBpmFromWheel(event) {
  event.preventDefault();
  changeBpm(arpeggioBpm + (event.deltaY < 0 ? 1 : -1));
}

function drawHUD() {
  if (!isAudioStarted) return;

  push();
  noStroke();
  textAlign(CENTER, TOP);
  fill(230, 223, 213, 190);
  textSize(constrain(width / 90, 13, 16));
  let bassStr = stableBassRoot ? " [−]" : "";
  let octaveStr = stableOctaveHigh ? " [+]" : "";
  let chordLabel = getChordLabel(currentKeyIndex, stableDegree, stableChordType);
  let keyText = `主調 ${baseNotes[currentKeyIndex]} 大調`;
  let chordText = `和弦 ${chordLabel}${bassStr}${octaveStr}`;
  let centerX = width / 2;
  let hudY = 82;
  let uiContainer = document.getElementById("ui-container");
  if (uiContainer && !uiContainer.classList.contains("is-hidden")) {
    hudY = max(hudY, uiContainer.getBoundingClientRect().bottom + 10);
  }
  let separatorWidth = textWidth("|");
  let separatorGap = 9;

  textAlign(RIGHT, TOP);
  text(keyText, centerX - separatorWidth / 2 - separatorGap, hudY);
  textAlign(CENTER, TOP);
  text("|", centerX, hudY);
  textAlign(LEFT, TOP);
  text(chordText, centerX + separatorWidth / 2 + separatorGap, hudY);
  pop();
}

function recordPerformanceChord(isActive) {
  if (!isAudioStarted) return;
  if (!isActive) {
    lastRecordedChordKey = "";
    return;
  }

  let label = getChordLabel(currentKeyIndex, stableDegree, stableChordType);
  let chordKey = `${currentKeyIndex}:${stableDegree}`;
  if (chordKey === lastRecordedChordKey) return;

  performanceChordHistory.push({
    label,
    degree: stableDegree,
    color: [...(degreeColors[stableDegree] || degreeColors[0])]
  });
  performanceDegreeCounts[stableDegree]++;
  if (performanceChordHistory.length > 48) performanceChordHistory.shift();
  lastRecordedChordKey = chordKey;
}

function updateEndingGesture() {
  if (!isAudioStarted) {
    endingGestureFrames = 0;
    return false;
  }

  let visibleHands = Array.isArray(hands)
    ? hands.filter(hand => hand && hand.keypoints && hand.keypoints.length >= 21)
    : [];
  let bothFists = visibleHands.length === 2 &&
    visibleHands.every(hand => countExtendedFingersAccurate(hand.keypoints) === 0);

  endingGestureFrames = bothFists ? endingGestureFrames + 1 : 0;
  return endingGestureFrames >= ENDING_GESTURE_HOLD_FRAMES;
}

function finishPerformance() {
  if (isPerformanceEnded || !isAudioStarted) return;

  let seedText = performanceDegreeCounts.join(",") + "|" +
    performanceChordHistory.map(chord => chord.label).join("|");
  let seed = performanceStartedAt ^ Math.imul(performanceSequence, 0x9E3779B9);
  for (let i = 0; i < seedText.length; i++) {
    seed = (Math.imul(seed, 31) + seedText.charCodeAt(i)) | 0;
  }
  artworkSeed = (seed >>> 0) || 1;
  isPerformanceEnded = true;
  endingGestureFrames = 0;

  if (masterGain && masterGain.gain) {
    masterGain.gain.rampTo(0, FADE_OUT_TIME);
  }
  updatePerformanceControls(true);
  createPerformanceArtwork();
}

function updatePerformanceControls(isEnded) {
  let performanceControls = document.getElementById("performance-controls");
  let postPerformanceControls = document.getElementById("post-performance-controls");
  let endPerformanceButton = document.getElementById("end-performance-button");
  let uiContainer = document.getElementById("ui-container");
  if (performanceControls) {
    performanceControls.hidden = isEnded;
    performanceControls.style.display = isEnded ? "none" : "flex";
  }
  if (postPerformanceControls) {
    postPerformanceControls.hidden = !isEnded;
    postPerformanceControls.style.display = isEnded ? "flex" : "none";
  }
  if (endPerformanceButton) {
    endPerformanceButton.hidden = isEnded;
  }
  if (uiContainer && isEnded) {
    if (uiHideTimer !== null) {
      clearTimeout(uiHideTimer);
      uiHideTimer = null;
    }
    uiContainer.classList.remove("is-hidden");
  }
}

function drawInkPerformanceBackground(g) {
  g.background(5, 7, 18);
  let randomValue = createArtworkRandom(artworkSeed);
  let ctx = g.drawingContext;
  let radius = max(width, height);
  let baseHue = randomValue(0, 360);
  let hueOffsets = [0, 58, 132, 208, 286, 332];
  let washes = [
    { x: 0.2, y: 0.2, size: 0.72 },
    { x: 0.76, y: 0.25, size: 0.76 },
    { x: 0.75, y: 0.78, size: 0.78 },
    { x: 0.24, y: 0.78, size: 0.66 },
    { x: 0.49, y: 0.48, size: 0.56 },
    { x: 0.5, y: 0.9, size: 0.62 }
  ];

  ctx.save();
  ctx.globalCompositeOperation = "screen";
  for (let i = 0; i < washes.length; i++) {
    let wash = washes[i];
    let hue = (baseHue + hueOffsets[i] + randomValue(-18, 18) + 360) % 360;
    wash.pigment = artworkHslToRgb(
      hue,
      randomValue(0.68, 0.9),
      randomValue(0.28, 0.4)
    );
    wash.color = `rgba(${wash.pigment[0]}, ${wash.pigment[1]}, ${wash.pigment[2]}, ${randomValue(0.32, 0.46)})`;
    let centerX = width * wash.x;
    let centerY = height * wash.y;
    let washRadius = radius * wash.size;
    let gradient = ctx.createRadialGradient(centerX, centerY, 0, centerX, centerY, washRadius);
    gradient.addColorStop(0, wash.color);
    gradient.addColorStop(0.42, wash.color);
    gradient.addColorStop(1, "rgba(5, 7, 18, 0)");
    ctx.fillStyle = gradient;
    ctx.fillRect(0, 0, width, height);
  }

  ctx.globalCompositeOperation = "source-over";
  let vignette = ctx.createRadialGradient(
    width * 0.5, height * 0.48, height * 0.1,
    width * 0.5, height * 0.48, radius * 0.9
  );
  vignette.addColorStop(0, "rgba(3, 4, 8, 0)");
  vignette.addColorStop(1, "rgba(2, 3, 10, 0.54)");
  ctx.fillStyle = vignette;
  ctx.fillRect(0, 0, width, height);

  ctx.globalCompositeOperation = "soft-light";
  for (let i = 0; i < 160; i++) {
    let x = randomValue(0, width);
    let y = randomValue(0, height);
    let length = randomValue(12, 88);
    ctx.beginPath();
    ctx.moveTo(x, y);
    ctx.bezierCurveTo(
      x + length * 0.3, y + randomValue(-1.5, 1.5),
      x + length * 0.7, y + randomValue(-1.5, 1.5),
      x + length, y + randomValue(-1.5, 1.5)
    );
    ctx.strokeStyle = `rgba(205, 176, 142, ${randomValue(0.025, 0.075)})`;
    ctx.lineWidth = randomValue(0.25, 0.7);
    ctx.stroke();
  }
  ctx.restore();

  let grainColors = washes.map(wash => wash.pigment);
  g.noStroke();
  for (let i = 0; i < 520; i++) {
    let grain = grainColors[Math.floor(randomValue(0, grainColors.length))];
    g.fill(grain[0], grain[1], grain[2], randomValue(2, 8));
    g.ellipse(randomValue(0, width), randomValue(0, height), randomValue(0.5, 1.5));
  }
}

function artworkHslToRgb(hue, saturation, lightness) {
  let chroma = (1 - Math.abs(2 * lightness - 1)) * saturation;
  let hueSector = ((hue % 360) + 360) % 360 / 60;
  let secondary = chroma * (1 - Math.abs(hueSector % 2 - 1));
  let rgb;

  if (hueSector < 1) rgb = [chroma, secondary, 0];
  else if (hueSector < 2) rgb = [secondary, chroma, 0];
  else if (hueSector < 3) rgb = [0, chroma, secondary];
  else if (hueSector < 4) rgb = [0, secondary, chroma];
  else if (hueSector < 5) rgb = [secondary, 0, chroma];
  else rgb = [chroma, 0, secondary];

  let lightnessOffset = lightness - chroma / 2;
  return rgb.map(channel => Math.round((channel + lightnessOffset) * 255));
}

function createPerformanceArtwork() {
  if (artworkGraphic) artworkGraphic.remove();
  artworkGraphic = createGraphics(width, height);
  let g = artworkGraphic;
  let totalUses = performanceDegreeCounts.reduce((total, count) => total + count, 0);
  if (totalUses === 0) {
    g.background(22, 14, 10);
    let ctx = g.drawingContext;
    let glow = ctx.createRadialGradient(
      width * 0.5, height * 0.48, 0,
      width * 0.5, height * 0.48, max(width, height) * 0.78
    );
    glow.addColorStop(0, "rgba(92, 63, 48, 0.24)");
    glow.addColorStop(1, "rgba(22, 14, 10, 0)");
    ctx.fillStyle = glow;
    ctx.fillRect(0, 0, width, height);
    return;
  }

  let randomValue = createArtworkRandom(artworkSeed);
  let metrics = performanceDegreeCounts
    .map((uses, degree) => ({
      degree,
      uses,
      share: uses / totalUses,
      layers: 12 + Math.round((uses / totalUses) * 48),
      sparkles: 7 + Math.round((uses / totalUses) * 42),
      color: degreeColors[degree]
    }))
    .filter(metric => metric.uses > 0);
  let averageColor = [0, 0, 0];

  for (let metric of metrics) {
    for (let i = 0; i < 3; i++) {
      averageColor[i] += metric.color[i] * metric.share;
    }
  }

  drawInkPerformanceBackground(g);
  let ctx = g.drawingContext;
  let glow = ctx.createRadialGradient(width * 0.5, height * 0.52, 0, width * 0.5, height * 0.52, max(width, height) * 0.74);
  glow.addColorStop(0, `rgba(${averageColor[0]}, ${averageColor[1]}, ${averageColor[2]}, 0.2)`);
  glow.addColorStop(1, "rgba(5, 7, 18, 0)");
  ctx.fillStyle = glow;
  ctx.fillRect(0, 0, width, height);

  let accentColor = metrics.length > 1
    ? metrics[metrics.length - 1].color
    : degreeColors[(metrics[0].degree + 3) % degreeColors.length];
  let accentGlow = ctx.createRadialGradient(
    width * 0.78, height * 0.3, 0,
    width * 0.78, height * 0.3, max(width, height) * 0.52
  );
  accentGlow.addColorStop(0, `rgba(${accentColor[0]}, ${accentColor[1]}, ${accentColor[2]}, 0.11)`);
  accentGlow.addColorStop(1, "rgba(5, 7, 18, 0)");
  ctx.fillStyle = accentGlow;
  ctx.fillRect(0, 0, width, height);

  let sparkleColors = metrics.map(metric => metric.color);
  sparkleColors.push(averageColor);
  for (let i = 0; i < 220; i++) {
    let x = randomValue(0, width);
    let y = randomValue(height * 0.08, height * 0.92);
    let alpha = randomValue(6, 20);
    let sparkleColor = sparkleColors[Math.floor(randomValue(0, sparkleColors.length))];
    g.noStroke();
    g.fill(sparkleColor[0], sparkleColor[1], sparkleColor[2], alpha);
    g.ellipse(x, y, randomValue(0.45, 1.35));
  }

  drawArtworkBackgroundContours(g, metrics, totalUses, randomValue);
  drawArtworkBackgroundBezier(g, metrics, totalUses, randomValue);

  for (let i = 0; i < metrics.length; i++) {
    let metric = metrics[i];
    metric.amplitude = height * (0.08 + metric.share * 0.23) * randomValue(0.9, 1.12);
    metric.thickness = height * (0.045 + metric.share * 0.13) * randomValue(0.9, 1.12);
    metric.centerY = height * 0.5 +
      (i - (metrics.length - 1) / 2) * height * 0.035 +
      height * randomValue(-0.035, 0.035);
    metric.wavelength = width /
      (ARTWORK_WAVE_CYCLES[metric.degree] + randomValue(-0.13, 0.13));
    metric.cycles = width / metric.wavelength;
    metric.phase = ARTWORK_WAVE_PHASES[metric.degree] + randomValue(-0.38, 0.38);
    metric.ribbonCount = 1 + Math.round(metric.share * 2);
    let layersPerRibbon = Math.floor(metric.layers / metric.ribbonCount);
    let remainingLayers = metric.layers % metric.ribbonCount;
    metric.ribbons = [];
    for (let ribbonIndex = 0; ribbonIndex < metric.ribbonCount; ribbonIndex++) {
      let position = ribbonIndex - (metric.ribbonCount - 1) / 2;
      let ribbonWidth = metric.thickness * 1.35 / metric.ribbonCount;
      metric.ribbons.push({
        width: ribbonWidth,
        offset: position * ribbonWidth * 0.85,
        cycles: metric.cycles + position * 0.055 + randomValue(-0.035, 0.035),
        phaseOffset: position * 0.24 + randomValue(-0.14, 0.14),
        twistTurns: 0.82 + metric.share * 0.36 + ribbonIndex * 0.08 +
          randomValue(-0.1, 0.1),
        twistPhase: metric.phase + ribbonIndex * Math.PI * 0.72 + randomValue(-0.28, 0.28),
        layers: layersPerRibbon + (ribbonIndex < remainingLayers ? 1 : 0)
      });
    }
    drawArtworkWave(g, metric, randomValue);
    drawArtworkSparkles(g, metric, randomValue);
  }
  drawArtworkDecorativeLines(g, metrics, randomValue);
}

function artworkRibbonTwist(ribbon, t) {
  return t * TWO_PI * ribbon.twistTurns + ribbon.twistPhase;
}

function artworkRibbonWidthScale(ribbon, t) {
  let faceAngle = artworkRibbonTwist(ribbon, t);
  return (0.12 + 0.88 * abs(cos(faceAngle))) * (0.84 + 0.16 * sin(t * PI));
}

function artworkRibbonCenterY(metric, ribbon, t, variation) {
  let phase = t * TWO_PI * ribbon.cycles + metric.phase + ribbon.phaseOffset + variation * 0.001;
  let primary = sin(phase) * 0.84;
  let fold = sin(phase * 2 + metric.phase * 0.18) * 0.11;
  let longCurve = sin(phase * 0.5 - metric.phase * 0.22) * 0.06;
  let envelope = 0.9 + 0.1 * sin(t * PI);
  let twist = sin(artworkRibbonTwist(ribbon, t)) * ribbon.width * 0.24;
  return metric.centerY + ribbon.offset + (primary + fold + longCurve) * metric.amplitude * envelope + twist;
}

function artworkRibbonPoint(metric, ribbon, t, across, variation) {
  let margin = width * 0.035;
  let centerX = -margin + (width + margin * 2) * t;
  let y = artworkRibbonCenterY(metric, ribbon, t, variation);
  let before = max(0, t - 0.002);
  let after = min(1, t + 0.002);
  let slope = (artworkRibbonCenterY(metric, ribbon, after, variation) -
    artworkRibbonCenterY(metric, ribbon, before, variation)) /
    ((after - before) * (width + margin * 2));
  let normalLength = sqrt(1 + slope * slope);
  let normalX = -slope / normalLength;
  let normalY = 1 / normalLength;
  let offset = across * ribbon.width * artworkRibbonWidthScale(ribbon, t);
  return {
    x: centerX + normalX * offset,
    y: y + normalY * offset
  };
}

function traceArtworkRibbonStrand(ctx, metric, ribbon, across, variation) {
  let samples = 240;
  ctx.beginPath();
  for (let i = 0; i <= samples; i++) {
    let t = i / samples;
    let point = artworkRibbonPoint(metric, ribbon, t, across, variation);
    if (i === 0) ctx.moveTo(point.x, point.y);
    else ctx.lineTo(point.x, point.y);
  }
}

function traceArtworkRibbonReflection(ctx, metric, ribbon) {
  let samples = 240;
  ctx.beginPath();
  for (let i = 0; i <= samples; i++) {
    let t = i / samples;
    let face = cos(artworkRibbonTwist(ribbon, t));
    let point = artworkRibbonPoint(metric, ribbon, t, face * 0.28, 0);
    if (i === 0) ctx.moveTo(point.x, point.y);
    else ctx.lineTo(point.x, point.y);
  }
}

function fillArtworkRibbon(ctx, metric, ribbon) {
  let samples = 240;
  ctx.beginPath();
  for (let i = 0; i <= samples; i++) {
    let t = i / samples;
    let point = artworkRibbonPoint(metric, ribbon, t, -0.5, 0);
    if (i === 0) ctx.moveTo(point.x, point.y);
    else ctx.lineTo(point.x, point.y);
  }
  for (let i = samples; i >= 0; i--) {
    let t = i / samples;
    let point = artworkRibbonPoint(metric, ribbon, t, 0.5, 0);
    ctx.lineTo(point.x, point.y);
  }
  ctx.closePath();
  ctx.fillStyle = `rgba(${metric.color[0]}, ${metric.color[1]}, ${metric.color[2]}, ${0.085 + metric.share * 0.055})`;
  ctx.shadowColor = `rgba(${metric.color[0]}, ${metric.color[1]}, ${metric.color[2]}, 0.75)`;
  ctx.shadowBlur = max(8, ribbon.width * 0.22);
  ctx.fill();
  ctx.shadowBlur = 0;
}

function drawArtworkRibbon(g, metric, ribbon, randomValue) {
  let ctx = g.drawingContext;
  ctx.save();
  ctx.globalCompositeOperation = "screen";
  ctx.lineCap = "round";
  ctx.lineJoin = "round";

  fillArtworkRibbon(ctx, metric, ribbon);

  for (let layer = 0; layer < ribbon.layers; layer++) {
    let normalizedLayer = ribbon.layers <= 1 ? 0 : layer / (ribbon.layers - 1) * 2 - 1;
    let across = normalizedLayer * 0.41;
    let variation = layer - ribbon.layers * 0.5;
    traceArtworkRibbonStrand(ctx, metric, ribbon, across, variation);
    let isHighlight = layer % 7 === 0;
    let alpha = isHighlight ? randomValue(0.17, 0.3) : randomValue(0.055, 0.14);
    ctx.strokeStyle = isHighlight
      ? `rgba(${min(255, metric.color[0] + 46)}, ${min(255, metric.color[1] + 46)}, ${min(255, metric.color[2] + 46)}, ${alpha})`
      : `rgba(${metric.color[0]}, ${metric.color[1]}, ${metric.color[2]}, ${alpha})`;
    ctx.lineWidth = isHighlight ? randomValue(0.75, 1.05) : randomValue(0.4, 0.72);
    ctx.stroke();
  }

  traceArtworkRibbonStrand(ctx, metric, ribbon, -0.47, 0);
  ctx.strokeStyle = `rgba(${min(255, metric.color[0] + 34)}, ${min(255, metric.color[1] + 34)}, ${min(255, metric.color[2] + 34)}, 0.25)`;
  ctx.lineWidth = 0.8;
  ctx.stroke();
  traceArtworkRibbonStrand(ctx, metric, ribbon, 0.47, 0);
  ctx.strokeStyle = `rgba(${metric.color[0]}, ${metric.color[1]}, ${metric.color[2]}, 0.28)`;
  ctx.lineWidth = 0.65;
  ctx.stroke();

  traceArtworkRibbonReflection(ctx, metric, ribbon);
  ctx.strokeStyle = `rgba(255, 249, 235, ${0.14 + metric.share * 0.1})`;
  ctx.lineWidth = max(1, ribbon.width * 0.12);
  ctx.shadowColor = "rgba(255, 249, 235, 0.65)";
  ctx.shadowBlur = max(3, ribbon.width * 0.08);
  ctx.stroke();
  ctx.shadowBlur = 0;
  ctx.restore();
}

function drawArtworkWave(g, metric, randomValue) {
  for (let ribbon of metric.ribbons) {
    drawArtworkRibbon(g, metric, ribbon, randomValue);
  }
}

function drawArtworkDecorativeLines(g, metrics, randomValue) {
  let ctx = g.drawingContext;
  ctx.save();
  ctx.globalCompositeOperation = "screen";
  ctx.lineCap = "round";

  for (let metric of metrics) {
    let linesPerRibbon = 5 + Math.floor(metric.share * 8);
    for (let ribbon of metric.ribbons) {
      for (let i = 0; i < linesPerRibbon; i++) {
        let across = randomValue(-0.82, 0.82);
        if (i % 3 === 0) across *= 1.45;
        traceArtworkRibbonStrand(ctx, metric, ribbon, across, randomValue(-150, 150));
        let alpha = randomValue(0.08, 0.22);
        let color = i % 4 === 0 ? [255, 246, 232] : [220, 236, 255];
        ctx.strokeStyle = `rgba(${color[0]}, ${color[1]}, ${color[2]}, ${alpha})`;
        ctx.lineWidth = randomValue(0.45, 0.9);
        if (i % 4 === 0) {
          ctx.shadowColor = "rgba(255, 249, 235, 0.45)";
          ctx.shadowBlur = 2;
        }
        ctx.stroke();
        ctx.shadowBlur = 0;
      }
    }
  }
  ctx.restore();
}

function drawArtworkBackgroundContours(g, metrics, totalUses, randomValue) {
  let contourCount = constrain(4 + Math.floor(sqrt(totalUses) / 5), 4, 8);
  let forms = [
    {
      x: 0.27 + randomValue(-0.07, 0.07),
      y: 0.42 + randomValue(-0.06, 0.06),
      rx: 0.34 + randomValue(-0.035, 0.045),
      ry: 0.31 + randomValue(-0.04, 0.05),
      rotation: -0.22 + randomValue(-0.22, 0.22)
    },
    {
      x: 0.73 + randomValue(-0.07, 0.07),
      y: 0.58 + randomValue(-0.06, 0.06),
      rx: 0.36 + randomValue(-0.035, 0.045),
      ry: 0.33 + randomValue(-0.04, 0.05),
      rotation: 0.28 + randomValue(-0.22, 0.22)
    },
    {
      x: 0.5 + randomValue(-0.045, 0.045),
      y: 0.5 + randomValue(-0.05, 0.05),
      rx: 0.49 + randomValue(-0.03, 0.025),
      ry: 0.43 + randomValue(-0.035, 0.025),
      rotation: randomValue(-0.18, 0.18)
    }
  ];
  let pointsPerContour = 8;
  let ctx = g.drawingContext;

  ctx.save();
  ctx.globalCompositeOperation = "screen";
  for (let formIndex = 0; formIndex < forms.length; formIndex++) {
    let form = forms[formIndex];
    let colorA = metrics[formIndex % metrics.length].color;
    let colorB = metrics[(formIndex + 1) % metrics.length].color;
    let centerX = width * form.x;
    let centerY = height * form.y;
    let radiusX = width * form.rx;
    let radiusY = height * form.ry;
    let lobeStrength = randomValue(0.08, 0.16);
    let asymmetry = randomValue(0.035, 0.09);
    let fineVariation = randomValue(0.02, 0.065);

    for (let contourIndex = 0; contourIndex < contourCount; contourIndex++) {
      let scale = 0.72 + contourIndex / Math.max(1, contourCount - 1) * 0.31;
      let phase = formIndex * 1.8 + contourIndex * 0.19 + randomValue(-0.45, 0.45);
      let rotation = form.rotation + randomValue(-0.08, 0.08);
      let points = [];

      for (let pointIndex = 0; pointIndex < pointsPerContour; pointIndex++) {
        let angle = pointIndex / pointsPerContour * TWO_PI + rotation;
        let organicRadius = 1 +
          lobeStrength * sin(angle * 2 + phase) +
          asymmetry * sin(angle * 3 - phase * 0.7) +
          fineVariation * cos(angle * 5 + phase);
        points.push({
          x: centerX + cos(angle) * radiusX * scale * organicRadius,
          y: centerY + sin(angle) * radiusY * scale * organicRadius
        });
      }

      ctx.beginPath();
      ctx.moveTo(points[0].x, points[0].y);
      for (let pointIndex = 0; pointIndex < pointsPerContour; pointIndex++) {
        let previous = points[(pointIndex - 1 + pointsPerContour) % pointsPerContour];
        let current = points[pointIndex];
        let next = points[(pointIndex + 1) % pointsPerContour];
        let afterNext = points[(pointIndex + 2) % pointsPerContour];
        ctx.bezierCurveTo(
          current.x + (next.x - previous.x) / 6,
          current.y + (next.y - previous.y) / 6,
          next.x - (afterNext.x - current.x) / 6,
          next.y - (afterNext.y - current.y) / 6,
          next.x,
          next.y
        );
      }
      ctx.closePath();

      let gradient = ctx.createLinearGradient(centerX - radiusX, centerY - radiusY,
        centerX + radiusX, centerY + radiusY);
      gradient.addColorStop(0, `rgba(${colorA[0]}, ${colorA[1]}, ${colorA[2]}, 0.04)`);
      gradient.addColorStop(0.5, `rgba(${colorB[0]}, ${colorB[1]}, ${colorB[2]}, 0.14)`);
      gradient.addColorStop(1, `rgba(${colorA[0]}, ${colorA[1]}, ${colorA[2]}, 0.055)`);
      ctx.strokeStyle = gradient;
      ctx.lineWidth = 0.75 + (contourIndex % 3) * 0.18;
      ctx.shadowColor = `rgba(${colorB[0]}, ${colorB[1]}, ${colorB[2]}, 0.12)`;
      ctx.shadowBlur = 8;
      ctx.stroke();
      ctx.shadowBlur = 0;

      if (contourIndex % 2 === 0) {
        for (let pointIndex = formIndex % 2; pointIndex < pointsPerContour; pointIndex += 3) {
          let point = points[pointIndex];
          ctx.beginPath();
          ctx.fillStyle = `rgba(${colorB[0]}, ${colorB[1]}, ${colorB[2]}, 0.32)`;
          ctx.arc(point.x, point.y, 0.9 + randomValue(0, 0.7), 0, TWO_PI);
          ctx.fill();
        }
      }
    }
  }
  ctx.restore();
}

function drawArtworkBackgroundBezier(g, metrics, totalUses, randomValue) {
  let curveCount = constrain(3 + Math.floor(sqrt(totalUses) / 4), 3, 6);
  let samples = 220;
  let centerY = height * 0.5;
  let ctx = g.drawingContext;

  g.push();
  g.blendMode(ADD);
  g.noStroke();
  for (let pathIndex = 0; pathIndex < curveCount; pathIndex++) {
    let x0 = 0;
    let pathOffset = (pathIndex - (curveCount - 1) / 2) * height * 0.045;
    let y0 = centerY + pathOffset + height * randomValue(-0.12, 0.12);
    let x1 = width * randomValue(0.16, 0.4);
    let y1 = centerY + pathOffset + height * randomValue(-0.24, 0.24);
    let x2 = width * randomValue(0.6, 0.84);
    let y2 = centerY + pathOffset + height * randomValue(-0.24, 0.24);
    let x3 = width;
    let y3 = centerY + pathOffset + height * randomValue(-0.12, 0.12);
    let colorA = metrics[pathIndex % metrics.length].color;
    let colorB = metrics[(pathIndex + 1) % metrics.length].color;
    let clusterFrequency = randomValue(0.65, 1.1);
    let clusterPhase = randomValue(0, TWO_PI);

    ctx.save();
    ctx.beginPath();
    ctx.moveTo(x0, y0);
    ctx.bezierCurveTo(x1, y1, x2, y2, x3, y3);
    ctx.strokeStyle = `rgba(${colorA[0]}, ${colorA[1]}, ${colorA[2]}, 0.035)`;
    ctx.lineWidth = 0.55;
    ctx.stroke();
    ctx.restore();

    for (let i = 0; i <= samples; i++) {
      let t = i / samples;
      let cluster = 0.5 + 0.5 * sin(t * TWO_PI * clusterFrequency + clusterPhase);
      if (randomValue(0, 1) > 0.12 + cluster * 0.26) continue;
      t = constrain(t + randomValue(-0.0015, 0.0015), 0, 1);
      let inverse = 1 - t;
      let x = inverse ** 3 * x0 + 3 * inverse ** 2 * t * x1 +
        3 * inverse * t ** 2 * x2 + t ** 3 * x3;
      let y = inverse ** 3 * y0 + 3 * inverse ** 2 * t * y1 +
        3 * inverse * t ** 2 * y2 + t ** 3 * y3;
      let centerDistance = Math.hypot(x - width / 2, y - height / 2);
      let distanceRatio = constrain(centerDistance / (width * 0.48), 0, 1);
      let size = 0.45 + distanceRatio * 1.1 + randomValue(0, 0.55);
      let colorMix = constrain(t * 0.7 + randomValue(-0.15, 0.15), 0, 1);
      let r = lerp(lerp(colorA[0], colorB[0], colorMix), 195, 0.32);
      let green = lerp(lerp(colorA[1], colorB[1], colorMix), 205, 0.32);
      let b = lerp(lerp(colorA[2], colorB[2], colorMix), 220, 0.32);
      let alpha = (12 + cluster * 24) * (0.65 + distanceRatio * 0.35);

      g.fill(r, green, b, alpha * 0.22);
      g.ellipse(x, y, size * 3);
      g.fill(r, green, b, alpha);
      g.ellipse(x, y, size * 0.68);

      if (randomValue(0, 1) < 0.018) {
        g.fill(255, 250, 239, 68);
        g.ellipse(x, y, size * 1.5);
      }
    }
  }
  g.pop();
}

function drawArtworkSparkles(g, metric, randomValue) {
  for (let i = 0; i < metric.sparkles; i++) {
    let t = randomValue(0.025, 0.975);
    let x = t * width;
    let ribbon = metric.ribbons[Math.floor(randomValue(0, metric.ribbons.length))];
    let y = artworkRibbonCenterY(metric, ribbon, t, 0) +
      randomValue(-ribbon.width * 0.35, ribbon.width * 0.35);
    let size = randomValue(0.9, 1.8) + metric.share * 1.4;

    g.noStroke();
    g.fill(metric.color[0], metric.color[1], metric.color[2], 14);
    g.ellipse(x, y, size * 10);
    g.fill(metric.color[0], metric.color[1], metric.color[2], 58);
    g.ellipse(x, y, size * 3.6);
    g.fill(255, 250, 235, 235);
    g.ellipse(x, y, size * 0.72);
    if (i % 4 === 0) {
      g.stroke(255, 248, 229, 115);
      g.strokeWeight(0.5);
      g.line(x - size * 2.5, y, x + size * 2.5, y);
      g.line(x, y - size * 2.5, x, y + size * 2.5);
    }
  }
}

function createArtworkRandom(seed) {
  let state = seed >>> 0;
  return function(minValue, maxValue) {
    state = (state + 0x6D2B79F5) | 0;
    let value = Math.imul(state ^ state >>> 15, 1 | state);
    value ^= value + Math.imul(value ^ value >>> 7, 61 | value);
    let normalized = ((value ^ value >>> 14) >>> 0) / 4294967296;
    return minValue + normalized * (maxValue - minValue);
  };
}

function drawPerformanceEndScreen() {
  if (artworkGraphic) image(artworkGraphic, 0, 0, width, height);
}

function emitHandParticles(keypoints, col) {
  if (!keypoints) return;
  let tipIndexes = [4, 8, 12, 16, 20];
  for (let idx of tipIndexes) {
    let pt = keypoints[idx];
    if (!pt || random() > 0.021) continue;

    let position = mapCameraPoint(pt);
    particles.push(new LightParticle(position.x, position.y, col));
  }

  for (let i = 0; i < tipIndexes.length - 1; i++) {
    if (random() > 0.012) continue;
    let first = keypoints[tipIndexes[i]];
    let second = keypoints[tipIndexes[i + 1]];
    if (!first || !second) continue;

    let midpoint = mapCameraPoint({
      x: (first.x + second.x) / 2,
      y: (first.y + second.y) / 2
    });
    particles.push(new LightParticle(midpoint.x, midpoint.y, col));
  }
}

function drawResonanceFilaments() {
  let allTips = [];
  if (Array.isArray(hands) && hands.length > 0) {
    for (let hand of hands) {
      if (hand && hand.keypoints && hand.keypoints.length >= 21) {
        let side = getHandedness(hand);
        if (side !== "left" && side !== "right") {
          let wristX = mapCameraPoint(hand.keypoints[0]).x;
          side = wristX < width / 2 ? "left" : "right";
        }

        let tipIndexes = [4, 8, 12, 16, 20];
        for (let idx of tipIndexes) {
          let pt = hand.keypoints[idx];
          if (pt) {
            let position = mapCameraPoint(pt);
            allTips.push({
              x: position.x,
              y: position.y,
              side: side
            });
          }
        }
      }
    }
  }

  for (let i = 0; i < allTips.length; i++) {
    for (let j = i + 1; j < allTips.length; j++) {
      let d = dist(allTips[i].x, allTips[i].y, allTips[j].x, allTips[j].y);
      if (d > 25 && d < 120) {
        let alpha = map(d, 25, 120, 160, 0);
        let colorSet = allTips[i].side === allTips[j].side
          ? HAND_COLORS[allTips[i].side]
          : HAND_COLORS.bridge;
        stroke(colorSet[0], colorSet[1], colorSet[2], alpha);
        strokeWeight(map(d, 25, 110, 1.2, 0.2));
        line(allTips[i].x, allTips[i].y, allTips[j].x, allTips[j].y);
      }
    }
  }
}

function updateAndRenderParticles() {
  if (particles.length > 108) {
    particles.splice(0, particles.length - 108);
  }

  for (let i = particles.length - 1; i >= 0; i--) {
    particles[i].update();
    particles[i].display();
    if (particles[i].isDead()) {
      particles.splice(i, 1);
    }
  }
}

function updateAndRenderFireflies() {
  if (fireflies.length < 54 && random() < 0.0675) {
    fireflies.push(new FireflyParticle());
  }

  for (let i = fireflies.length - 1; i >= 0; i--) {
    fireflies[i].update();
    fireflies[i].display();
    if (fireflies[i].isDead()) {
      fireflies.splice(i, 1);
    }
  }
}

function saveArtwork() {
  saveCanvas('ResoHand_Performance_' + month() + day() + '_' + hour() + minute() + '_' + artworkSeed, 'png');
}

async function toggleCanvasRecording() {
  if (canvasRecordingFinalizing) return;
  if (canvasRecorder && canvasRecorder.state === "recording") {
    canvasRecordingFinalizing = true;
    updateCanvasRecordingButton(false);
    setCanvasRecordingStatus("正在整理影片...");
    canvasRecorder.stop();
    return;
  }

  let canvasElement = document.querySelector("canvas");
  if (!canvasElement || typeof canvasElement.captureStream !== "function" ||
      typeof MediaRecorder === "undefined") {
    setCanvasRecordingStatus("此瀏覽器不支援畫布錄影");
    return;
  }

  try {
    canvasRecordingStream = canvasElement.captureStream(30);
    if (!limiter || !Tone.context ||
        typeof Tone.context.createMediaStreamDestination !== "function") {
      throw new Error("Audio recording is not supported by the active audio context");
    }

    canvasRecordingAudioDestination = Tone.context.createMediaStreamDestination();
    limiter.connect(canvasRecordingAudioDestination);
    canvasRecordingStream.addTrack(
      canvasRecordingAudioDestination.stream.getAudioTracks()[0]
    );

    let supportedMimeTypes = [
      "video/mp4",
      "video/webm;codecs=vp9,opus",
      "video/webm;codecs=vp8,opus",
      "video/webm;codecs=vp9",
      "video/webm;codecs=vp8",
      "video/webm"
    ];
    let mimeType = typeof MediaRecorder.isTypeSupported === "function"
      ? supportedMimeTypes.find(type => MediaRecorder.isTypeSupported(type))
      : "";
    canvasRecorder = mimeType
      ? new MediaRecorder(canvasRecordingStream, { mimeType })
      : new MediaRecorder(canvasRecordingStream);
    if (canvasRecorder.mimeType.indexOf("mp4") < 0) {
      await loadWebmDurationFixer();
    }
    canvasRecordingChunks = [];
    canvasRecordingFailed = false;
    canvasRecorder.ondataavailable = event => {
      if (event.data && event.data.size > 0) canvasRecordingChunks.push(event.data);
    };
    canvasRecorder.onerror = event => {
      canvasRecordingFailed = true;
      console.error("Canvas Recording Error:", event.error);
      setCanvasRecordingStatus("錄影失敗，請重試");
    };
    canvasRecorder.onstop = downloadCanvasRecording;
    canvasRecorder.start();
    canvasRecordingStartedAt = Date.now();
    canvasRecordingFinalizing = false;
    updateCanvasRecordingButton(true);
    setCanvasRecordingStatus("正在錄製畫布與聲音");
  } catch (error) {
    stopCanvasRecordingStream();
    canvasRecorder = null;
    canvasRecordingFinalizing = false;
    updateCanvasRecordingButton(false);
    console.error("Canvas Recording Start Error:", error);
    setCanvasRecordingStatus("無法準備錄影，請重試");
  }
}

async function downloadCanvasRecording() {
  let recorderMimeType = canvasRecorder ? canvasRecorder.mimeType : "";
  stopCanvasRecordingStream();
  canvasRecorder = null;

  if (canvasRecordingFailed || canvasRecordingChunks.length === 0) {
    if (!canvasRecordingFailed) setCanvasRecordingStatus("沒有錄到畫面，請重試");
    canvasRecordingChunks = [];
    canvasRecordingFinalizing = false;
    updateCanvasRecordingButton(false);
    return;
  }

  setCanvasRecordingStatus("正在整理影片...");
  try {
    let mimeType = recorderMimeType || canvasRecordingChunks[0].type || "video/webm";
    let extension = mimeType.indexOf("mp4") >= 0 ? "mp4" : "webm";
    let recording = new Blob(canvasRecordingChunks, { type: mimeType });
    if (extension === "webm") {
      let fixWebmDuration = await loadWebmDurationFixer();
      recording = await fixWebmDuration(
        recording,
        Date.now() - canvasRecordingStartedAt,
        { logger: false }
      );
    }

    let downloadUrl = URL.createObjectURL(recording);
    let link = document.createElement("a");
    link.href = downloadUrl;
    link.download = `ResoHand_Canvas_${year()}${nf(month(), 2)}${nf(day(), 2)}.${extension}`;
    link.click();
    window.setTimeout(() => URL.revokeObjectURL(downloadUrl), 1000);
    setCanvasRecordingStatus("含聲音影片已下載");
  } catch (error) {
    console.error("Canvas Recording Finalization Error:", error);
    setCanvasRecordingStatus("影片整理失敗，請重新錄製");
  } finally {
    canvasRecordingChunks = [];
    canvasRecordingFinalizing = false;
    updateCanvasRecordingButton(false);
  }
}

function stopCanvasRecordingStream() {
  if (canvasRecordingAudioDestination && limiter) {
    limiter.disconnect(canvasRecordingAudioDestination);
    canvasRecordingAudioDestination = null;
  }
  if (canvasRecordingStream) {
    for (let track of canvasRecordingStream.getTracks()) track.stop();
    canvasRecordingStream = null;
  }
}

function loadWebmDurationFixer() {
  if (!webmDurationFixPromise) {
    webmDurationFixPromise = import(
      "https://cdn.jsdelivr.net/npm/@fix-webm-duration/fix@1.0.1/+esm"
    ).then(module => {
      if (typeof module.fixWebmDuration !== "function") {
        throw new Error("WebM duration fixer is unavailable");
      }
      return module.fixWebmDuration;
    }).catch(error => {
      webmDurationFixPromise = null;
      throw error;
    });
  }
  return webmDurationFixPromise;
}

function updateCanvasRecordingButton(isRecording) {
  let button = document.getElementById("canvas-record-button");
  if (!button) return;
  button.textContent = canvasRecordingFinalizing
    ? "處理影片中..."
    : isRecording ? "停止錄影" : "錄製畫布";
  button.disabled = canvasRecordingFinalizing;
  button.classList.toggle("is-recording", isRecording);
  button.setAttribute("aria-pressed", String(isRecording));
}

function setCanvasRecordingStatus(message) {
  let status = document.getElementById("canvas-recording-status");
  if (status) status.textContent = message;
}

class LightParticle {
  constructor(x, y, col) {
    this.x = x + random(-2, 2);
    this.y = y + random(-2, 2);
    this.noiseOffset = random(1000);
    this.vx = 0;
    this.vy = -0.4;
    this.lifespan = random(150, 240);
    this.maxLifespan = this.lifespan;
    this.color = col || color(240, 180, 100);
    this.size = random(12, 21);
  }

  update() {
    let noiseTime = frameCount * 0.003;
    this.vx = (noise(this.noiseOffset, noiseTime + this.y * 0.001) - 0.5) * 0.32;
    this.vy = -0.3 - noise(this.noiseOffset + 17, noiseTime + this.x * 0.001) * 0.28;
    this.x += this.vx;
    this.y += this.vy;
    this.lifespan--;
  }

  display() {
    let progress = 1 - this.lifespan / this.maxLifespan;
    let alpha = 120 * sin(progress * PI);
    let r = red(this.color);
    let g = green(this.color);
    let b = blue(this.color);

    noStroke();
    fill(r, g, b, alpha * 0.04);
    ellipse(this.x, this.y, this.size * 1.6);
    fill(r, g, b, alpha * 0.17);
    ellipse(this.x, this.y, this.size * 0.95);

    noFill();
    stroke(r, g, b, alpha * 0.35);
    strokeWeight(max(1.2, this.size * 0.13));
    ellipse(this.x, this.y, this.size * 0.9);
  }

  isDead() {
    return this.lifespan <= 0 || this.y < -this.size;
  }
}

class FireflyParticle {
  constructor() {
    this.x = random(width);
    this.y = height + random(0, 24);
    this.vx = random(-0.18, 0.18);
    this.vy = random(-0.85, -0.3);
    this.size = random(1.5, 4.2);
    this.age = 0;
    this.lifespan = random(180, 320);
    this.phase = random(TWO_PI);
  }

  update() {
    this.age++;
    this.x += this.vx + sin(this.age * 0.025 + this.phase) * 0.18;
    this.y += this.vy;
    if (this.x < 0) this.x = width;
    if (this.x > width) this.x = 0;
  }

  display() {
    let fadeIn = constrain(this.age / 24, 0, 1);
    let fadeOut = constrain((this.lifespan - this.age) / 35, 0, 1);
    let flicker = 0.45 + 0.55 * (0.5 + 0.5 * sin(frameCount * 0.09 + this.phase));
    let alpha = 150 * fadeIn * fadeOut * flicker;
    let [r, g, b] = currentGlowColor;

    noStroke();
    fill(r, g, b, alpha * 0.12);
    ellipse(this.x, this.y, this.size * 5);
    fill(r, g, b, alpha * 0.55);
    ellipse(this.x, this.y, this.size * 2);
    fill(255, 250, 230, alpha * 0.8);
    ellipse(this.x, this.y, this.size * 0.75);
  }

  isDead() {
    return this.age >= this.lifespan || this.y < -this.size * 5;
  }
}